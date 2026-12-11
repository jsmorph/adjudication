package localrun

import (
	"bytes"
	"context"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"adjudication/arb/runtime/proceeding"
	"adjudication/common/codexauth"
	"adjudication/common/lawyersearch"
	"adjudication/common/modelrequest"
)

func TestRenderInstructionsUsesTemplateData(t *testing.T) {
	path := filepath.Join(t.TempDir(), "lawyer.md.tmpl")
	if err := os.WriteFile(path, []byte("case={{.CaseID}} role={{.RoleID}} server={{.MCPServer}} url={{.MCPURL}}\n"), 0o644); err != nil {
		t.Fatalf("write template: %v", err)
	}
	got, err := renderInstructions(path, instructionData{
		CaseID:    "case-1",
		RoleID:    "plaintiff",
		MCPServer: "aar-case-1-plaintiff",
		MCPURL:    "http://example/mcp",
	})
	if err != nil {
		t.Fatalf("render instructions: %v", err)
	}
	for _, want := range []string{"case=case-1", "role=plaintiff", "server=aar-case-1-plaintiff", "url=http://example/mcp"} {
		if !strings.Contains(got, want) {
			t.Fatalf("rendered instructions missing %q: %s", want, got)
		}
	}
}

func TestRenderInstructionsRejectsMissingTemplateKey(t *testing.T) {
	path := filepath.Join(t.TempDir(), "bad.md.tmpl")
	if err := os.WriteFile(path, []byte("{{.Missing}}\n"), 0o644); err != nil {
		t.Fatalf("write template: %v", err)
	}
	_, err := renderInstructions(path, instructionData{CaseID: "case-1"})
	if err == nil {
		t.Fatalf("expected missing key error")
	}
}

func TestPiCouncilInstructionsUseProxyToolNames(t *testing.T) {
	path := filepath.Join("..", "..", "agent-instructions", "pi-council.md.tmpl")
	got, err := renderInstructions(path, instructionData{
		CaseID:    "case-1",
		MemberID:  "C1",
		MCPServer: defaultPiMCPServer,
		MCPURL:    "http://127.0.0.1:19780/mcp?case_id=case-1&member_id=C1",
	})
	if err != nil {
		t.Fatalf("render instructions: %v", err)
	}
	for _, want := range []string{"aar_wait_for_opportunity", "aar_get_case", "aar_list_evidence", "aar_stat_evidence", "aar_read_evidence_range", "aar_submit_council_vote"} {
		if !strings.Contains(got, want) {
			t.Fatalf("rendered instructions missing %q:\n%s", want, got)
		}
	}
	for _, want := range []string{"After `aar_submit_council_vote` returns `ok: true`", "Do not call `aar_wait_for_opportunity` again after your vote is accepted"} {
		if !strings.Contains(got, want) {
			t.Fatalf("rendered instructions missing stop rule %q:\n%s", want, got)
		}
	}
}

func TestHandleLawyerExitAllowsDeliberation(t *testing.T) {
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path != "/lawyerapi/v1/status" {
			t.Fatalf("path = %q", r.URL.Path)
		}
		if r.URL.Query().Get("case_id") != "case-1" || r.URL.Query().Get("role_id") != "defendant" {
			t.Fatalf("query = %q", r.URL.RawQuery)
		}
		w.Header().Set("Content-Type", "application/json")
		if _, err := w.Write([]byte(`{"status":"waiting","phase":"deliberation","case_status":"open","current_opportunity":null}`)); err != nil {
			t.Fatalf("write response: %v", err)
		}
	}))
	defer server.Close()

	state := &runState{
		opts:     Options{CaseID: "case-1"},
		caseBase: server.URL,
	}
	if err := state.handleLawyerExit(context.Background(), "docker", "openclaw-defendant", "defendant"); err != nil {
		t.Fatalf("handle exit: %v", err)
	}
}

func TestHandleLawyerExitRejectsAttorneyPhase(t *testing.T) {
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		if _, err := w.Write([]byte(`{"status":"waiting","phase":"closings","case_status":"open","current_opportunity":{"opportunity_id":"closings:plaintiff","role_id":"plaintiff","phase":"closings"}}`)); err != nil {
			t.Fatalf("write response: %v", err)
		}
	}))
	defer server.Close()

	state := &runState{
		opts:     Options{CaseID: "case-1"},
		caseBase: server.URL,
	}
	err := state.handleLawyerExit(context.Background(), "podman", "pi-lawyer-defendant", "defendant")
	if err == nil || !strings.Contains(err.Error(), "podman process pi-lawyer-defendant exited before case completion") {
		t.Fatalf("error = %v", err)
	}
}

func TestLawyerProcessRole(t *testing.T) {
	for name, want := range map[string]string{
		"openclaw-plaintiff":  "plaintiff",
		"pi-lawyer-defendant": "defendant",
	} {
		if got, ok := lawyerProcessRole(name); !ok || got != want {
			t.Fatalf("lawyerProcessRole(%q) = %q, %v", name, got, ok)
		}
	}
	for _, name := range []string{"pi-C1", "openclaw-", "pi-lawyer-"} {
		if got, ok := lawyerProcessRole(name); ok {
			t.Fatalf("lawyerProcessRole(%q) = %q, true", name, got)
		}
	}
}

func TestWaitForCaseOutcomeReturnsDelayedOutcome(t *testing.T) {
	caseDone := make(chan caseOutcome, 1)
	go func() {
		time.Sleep(10 * time.Millisecond)
		caseDone <- caseOutcome{result: proceeding.Result{Status: "ok", Resolution: "demonstrated"}}
	}()
	outcome, ok := waitForCaseOutcome(caseDone, time.Second)
	if !ok {
		t.Fatalf("waitForCaseOutcome returned no outcome")
	}
	if outcome.result.Status != "ok" || outcome.result.Resolution != "demonstrated" {
		t.Fatalf("outcome = %#v", outcome.result)
	}
}

func TestWaitForCaseOutcomeReturnsFalseOnTimeout(t *testing.T) {
	caseDone := make(chan caseOutcome, 1)
	if outcome, ok := waitForCaseOutcome(caseDone, 10*time.Millisecond); ok {
		t.Fatalf("waitForCaseOutcome returned %#v", outcome)
	}
}

func TestLawyerInstructionsIncludeInvestigationAndJournal(t *testing.T) {
	path := filepath.Join("..", "..", "agent-instructions", "lawyer.md.tmpl")
	for _, workDir := range []string{openClawCodexContainerHome, piContainerHome} {
		got, err := renderInstructions(path, instructionData{
			CaseID:    "case-1",
			RoleID:    "plaintiff",
			MCPServer: "aar-case-1-plaintiff",
			MCPURL:    "http://127.0.0.1:19780/mcp?case_id=case-1&role_id=plaintiff",
			WorkDir:   workDir,
		})
		if err != nil {
			t.Fatalf("render instructions: %v", err)
		}
		for _, want := range []string{"home directory for this run at `" + workDir + "`", workDir + "/aar-work-notes.md", "Investigate before each filing, including the opening statement", "Evidence admission and investigation are separate"} {
			if !strings.Contains(got, want) {
				t.Fatalf("rendered instructions missing %q:\n%s", want, got)
			}
		}
	}
}

func TestCouncilInstructionsStateOutputLimit(t *testing.T) {
	got, err := renderInstructions(filepath.Join("..", "..", "agent-instructions", "pi-council.md.tmpl"), instructionData{
		CaseID:          "case-1",
		MemberID:        "C1",
		MCPServer:       "aar",
		MaxOutputTokens: piCouncilMaxOutputTokens,
	})
	if err != nil {
		t.Fatalf("render instructions: %v", err)
	}
	if !strings.Contains(got, "at most 16384 output tokens") {
		t.Fatalf("council instructions do not state the output limit:\n%s", got)
	}
}

func TestRemoteLawyerSkillIncludesConnectionAndWorkLoop(t *testing.T) {
	path := filepath.Join("..", "..", "agent-instructions", "openclaw-remote-lawyer-skill.md.tmpl")
	mcpJSON := `{"url":"http://aar.example:8001/mcp?case_id=case-1&role_id=plaintiff","transport":"streamable-http","headers":{"Authorization":"Bearer token-1"}}`
	got, err := renderInstructions(path, instructionData{
		CaseID:    "case-1",
		RoleID:    "plaintiff",
		MCPServer: "aar-case-1-plaintiff",
		MCPURL:    "http://aar.example:8001/mcp?case_id=case-1&role_id=plaintiff",
		MCPJSON:   mcpJSON,
	})
	if err != nil {
		t.Fatalf("render instructions: %v", err)
	}
	for _, want := range []string{"openclaw mcp set", "aar-case-1-plaintiff", "Bearer token-1", "wait_for_opportunity", "send_work_notes", "submit_evidence", "submit_decision", "/aar-codex/aar-work-notes.md", "Investigate before each filing, including the opening statement"} {
		if !strings.Contains(got, want) {
			t.Fatalf("rendered skill missing %q:\n%s", want, got)
		}
	}
}

func TestWritePiConfigFromRosterEntry(t *testing.T) {
	maxTokens := int64(1234)
	allowFallbacks := false
	home := t.TempDir()
	model, _, err := writePiConfig(home, councilRosterEntry{
		MemberID: "C1",
		RequestSpec: &modelrequest.Spec{
			Endpoint: "openrouter",
			Model:    "anthropic/claude-sonnet-4",
			Provider: &modelrequest.ProviderConstraints{
				Only:           []string{"anthropic"},
				AllowFallbacks: &allowFallbacks,
				Quantizations:  []string{"bf16"},
			},
			Request: modelrequest.RequestParameters{MaxOutputTokens: &maxTokens},
		},
	})
	if err != nil {
		t.Fatalf("write Pi config: %v", err)
	}
	if model != "anthropic/claude-sonnet-4" {
		t.Fatalf("model = %q", model)
	}
	settings := readJSONMap(t, filepath.Join(home, ".pi", "agent", "settings.json"))
	if settings["defaultProvider"] != "openrouter" || settings["defaultModel"] != "anthropic/claude-sonnet-4" {
		t.Fatalf("settings = %#v", settings)
	}
	assertBuiltinMCPDisabled(t, settings)
	models := readJSONMap(t, filepath.Join(home, ".pi", "agent", "models.json"))
	providers := models["providers"].(map[string]any)
	openrouter := providers["openrouter"].(map[string]any)
	modelList := openrouter["models"].([]any)
	modelEntry := modelList[0].(map[string]any)
	if modelEntry["maxTokens"] != float64(maxTokens) {
		t.Fatalf("model entry maxTokens = %#v", modelEntry["maxTokens"])
	}
	compat := modelEntry["compat"].(map[string]any)
	routing := compat["openRouterRouting"].(map[string]any)
	if routing["allow_fallbacks"] != false {
		t.Fatalf("routing = %#v", routing)
	}
	quantizations := routing["quantizations"].([]any)
	if len(quantizations) != 1 || quantizations[0] != "bf16" {
		t.Fatalf("routing quantizations = %#v", routing["quantizations"])
	}
}

func TestWritePiMCPConfigWritesAdapterConfig(t *testing.T) {
	for _, directTools := range []bool{false, true} {
		dir := t.TempDir()
		state := &runState{token: "token-1"}
		if err := state.writePiMCPConfig(dir, "aar", "http://127.0.0.1:19780/mcp?case_id=case-1&member_id=C1", directTools, false); err != nil {
			t.Fatalf("write Pi MCP config: %v", err)
		}
		path := filepath.Join(dir, "mcp-adapter.json")
		if len(state.secretFiles) != 1 || state.secretFiles[0] != path {
			t.Fatalf("secret files = %#v", state.secretFiles)
		}
		config := readJSONMap(t, path)
		settings := config["settings"].(map[string]any)
		guard, _ := settings["outputGuard"].(map[string]any)
		if settings["allowInstall"] != false || settings["namespaceProxyTools"] != false || guard["maxBytes"] != float64(piMCPOutputMaxBytes) {
			t.Fatalf("settings = %#v", settings)
		}
		server := config["mcpServers"].(map[string]any)["aar"].(map[string]any)
		if server["url"] != "http://127.0.0.1:19780/mcp?case_id=case-1&member_id=C1" {
			t.Fatalf("server = %#v", server)
		}
		if server["headers"].(map[string]any)["Authorization"] != "Bearer token-1" {
			t.Fatalf("headers = %#v", server["headers"])
		}
		if server["lifecycle"] != "keep-alive" || server["requestTimeoutMs"] != nil || server["directTools"] != directTools {
			t.Fatalf("server = %#v", server)
		}
		if _, ok := config["mcpServers"].(map[string]any)[lawyersearch.BraveServer]; ok {
			t.Fatalf("config has Brave server without Brave search: %#v", config["mcpServers"])
		}
	}
}

func TestWritePiMCPConfigAddsBraveServer(t *testing.T) {
	dir := t.TempDir()
	state := &runState{token: "token-1"}
	if err := state.writePiMCPConfig(dir, "aar", "http://127.0.0.1:19780/mcp?case_id=case-1&role_id=plaintiff", true, true); err != nil {
		t.Fatalf("write Pi MCP config: %v", err)
	}
	servers := readJSONMap(t, filepath.Join(dir, "mcp-adapter.json"))["mcpServers"].(map[string]any)
	if _, ok := servers["aar"]; !ok {
		t.Fatalf("servers = %#v", servers)
	}
	brave := servers[lawyersearch.BraveServer].(map[string]any)
	if brave["command"] != "node" || brave["toolPrefix"] != "none" || brave["directTools"] != true {
		t.Fatalf("Brave server = %#v", brave)
	}
	if _, ok := brave["env"].(map[string]any)[lawyersearch.APIKeyEnv]; ok {
		t.Fatalf("Brave server config holds the API key: %#v", brave["env"])
	}
}

func TestWritePiConfigAddsDefaultMaxTokens(t *testing.T) {
	home := t.TempDir()
	_, maxOutputTokens, err := writePiConfig(home, councilRosterEntry{
		MemberID: "C1",
		RequestSpec: &modelrequest.Spec{
			Endpoint: "openrouter",
			Model:    "anthropic/claude-opus-4.6-fast",
		},
	})
	if err != nil {
		t.Fatalf("write Pi config: %v", err)
	}
	models := readJSONMap(t, filepath.Join(home, ".pi", "agent", "models.json"))
	providers := models["providers"].(map[string]any)
	openrouter := providers["openrouter"].(map[string]any)
	modelList := openrouter["models"].([]any)
	modelEntry := modelList[0].(map[string]any)
	if maxOutputTokens != piCouncilMaxOutputTokens {
		t.Fatalf("writePiConfig limit = %d, want %d", maxOutputTokens, piCouncilMaxOutputTokens)
	}
	want := float64(piCouncilMaxOutputTokens)
	if modelEntry["maxTokens"] != want {
		t.Fatalf("model entry maxTokens = %#v, want %#v", modelEntry["maxTokens"], want)
	}
}

func TestWritePiConfigRejectsMissingRequestSpec(t *testing.T) {
	_, _, err := writePiConfig(t.TempDir(), councilRosterEntry{
		MemberID: "C1",
		Model:    "openrouter://anthropic/claude-sonnet-4",
	})
	if err == nil || !strings.Contains(err.Error(), "request_spec") {
		t.Fatalf("error = %v", err)
	}
}

func TestWritePiConfigRejectsUnsupportedRequestFields(t *testing.T) {
	temperature := 0.2
	_, _, err := writePiConfig(t.TempDir(), councilRosterEntry{
		MemberID: "C1",
		RequestSpec: &modelrequest.Spec{
			Endpoint: "openrouter",
			Model:    "model",
			Request:  modelrequest.RequestParameters{Temperature: &temperature},
		},
	})
	if err == nil || !strings.Contains(err.Error(), "temperature") {
		t.Fatalf("error = %v", err)
	}
}

var testNow = time.Date(2026, 12, 9, 0, 0, 0, 0, time.UTC)

func TestResolveLawyerAuthAutoPrefersCodexAuth(t *testing.T) {
	t.Setenv("OPENAI_API_KEY", "api-key")
	path := writeCodexAuth(t, t.TempDir(), testNow.Add(10*24*time.Hour))
	auth, err := resolveLawyerAuth(applyDefaults(Options{CodexAuthPath: path}), testNow)
	if err != nil {
		t.Fatalf("resolve lawyer auth: %v", err)
	}
	if auth.Mode != "codex" || auth.CodexAuthPath != path || auth.Codex.AccountID != "account-1" {
		t.Fatalf("auth = %#v", auth)
	}
}

func TestResolveLawyerAuthAutoFallsBackToAPIKey(t *testing.T) {
	t.Setenv("OPENAI_API_KEY", "api-key")
	auth, err := resolveLawyerAuth(applyDefaults(Options{
		CodexAuthPath: filepath.Join(t.TempDir(), "missing-auth.json"),
	}), testNow)
	if err != nil {
		t.Fatalf("resolve lawyer auth: %v", err)
	}
	if auth.Mode != "api-key" {
		t.Fatalf("auth = %#v", auth)
	}
}

func TestResolveLawyerAuthRequiresSelectedCredential(t *testing.T) {
	t.Setenv("OPENAI_API_KEY", "")
	missing := filepath.Join(t.TempDir(), "missing-auth.json")
	_, err := resolveLawyerAuth(applyDefaults(Options{CodexAuthPath: missing}), testNow)
	if err == nil || !strings.Contains(err.Error(), "lawyer auth requires") {
		t.Fatalf("auto error = %v", err)
	}
	_, err = resolveLawyerAuth(applyDefaults(Options{LawyerAuth: "codex", CodexAuthPath: missing}), testNow)
	if err == nil || !strings.Contains(err.Error(), "read Codex auth file") {
		t.Fatalf("codex error = %v", err)
	}
	_, err = resolveLawyerAuth(applyDefaults(Options{LawyerAuth: "api-key"}), testNow)
	if err == nil || !strings.Contains(err.Error(), "OPENAI_API_KEY") {
		t.Fatalf("api-key error = %v", err)
	}
	_, err = resolveLawyerAuth(applyDefaults(Options{LawyerAuth: "token"}), testNow)
	if err == nil || !strings.Contains(err.Error(), "invalid lawyer auth mode") {
		t.Fatalf("invalid mode error = %v", err)
	}
}

func TestResolveLawyerAuthChecksTokenLifetimeForLocalPiLawyer(t *testing.T) {
	path := writeCodexAuth(t, t.TempDir(), testNow.Add(2*time.Hour))
	_, err := resolveLawyerAuth(applyDefaults(Options{LawyerAuth: "codex", CodexAuthPath: path}), testNow)
	if err == nil || !strings.Contains(err.Error(), "renew it with codex login") {
		t.Fatalf("Pi lawyer error = %v", err)
	}
	for _, opts := range []Options{
		{PlaintiffLawyerAgent: LawyerAgentOpenClaw, DefendantLawyerAgent: LawyerAgentOpenClaw},
		{AutoLawyers: "plaintiff", PlaintiffLawyerAgent: LawyerAgentOpenClaw},
	} {
		opts.LawyerAuth = "codex"
		opts.CodexAuthPath = path
		if _, err := resolveLawyerAuth(applyDefaults(opts), testNow); err != nil {
			t.Fatalf("resolve lawyer auth for %+v: %v", opts, err)
		}
	}
}

func TestApplyDefaultsLawyerAgents(t *testing.T) {
	opts := applyDefaults(Options{DefendantLawyerAgent: " OpenClaw "})
	if opts.PlaintiffLawyerAgent != LawyerAgentPi || opts.DefendantLawyerAgent != LawyerAgentOpenClaw {
		t.Fatalf("agents = %q %q", opts.PlaintiffLawyerAgent, opts.DefendantLawyerAgent)
	}
	if opts.LawyerModel != DefaultLawyerModel || opts.LawyerThinking != DefaultLawyerThinking || opts.LawyerAuth != DefaultLawyerAuth {
		t.Fatalf("model %q thinking %q auth %q", opts.LawyerModel, opts.LawyerThinking, opts.LawyerAuth)
	}
	if opts.LawyerSearch != lawyersearch.OpenAI || opts.OpenClawImage != "agentcourt-openclaw" {
		t.Fatalf("search %q OpenClaw image %q", opts.LawyerSearch, opts.OpenClawImage)
	}
	if got := applyDefaults(Options{LawyerSearch: " Both "}).LawyerSearch; got != lawyersearch.Both {
		t.Fatalf("search = %q", got)
	}
}

func TestStartPiLawyerWithCodexAuth(t *testing.T) {
	state := newPiLawyerTestState(t, lawyerAuthConfig{
		Mode:  "codex",
		Codex: codexauth.Credential{AccessToken: "access-1", AccountID: "account-1", Expires: testNow.Add(240 * time.Hour)},
	})
	if err := state.startPiLawyer(context.Background(), "plaintiff", "19780"); err != nil {
		t.Fatalf("start Pi lawyer: %v", err)
	}
	<-state.processes[0].finished
	settingsDir := filepath.Join(state.opts.OutputDir, "pi-lawyer-plaintiff", ".pi", "agent")
	authPath := filepath.Join(settingsDir, "auth.json")
	info, err := os.Stat(authPath)
	if err != nil {
		t.Fatalf("stat Pi auth: %v", err)
	}
	if info.Mode().Perm() != 0o600 {
		t.Fatalf("Pi auth mode = %o", info.Mode().Perm())
	}
	entry := readJSONMap(t, authPath)["openai-codex"].(map[string]any)
	if entry["access"] != "access-1" || entry["refresh"] != "" || entry["accountId"] != "account-1" {
		t.Fatalf("Pi auth entry = %#v", entry)
	}
	settings := readJSONMap(t, filepath.Join(settingsDir, "settings.json"))
	if settings["defaultProvider"] != "openai-codex" || settings["defaultModel"] != DefaultLawyerModel {
		t.Fatalf("settings = %#v", settings)
	}
	assertBuiltinMCPDisabled(t, settings)
	server := readJSONMap(t, filepath.Join(settingsDir, "mcp-adapter.json"))["mcpServers"].(map[string]any)["aar"].(map[string]any)
	if server["url"] != "http://127.0.0.1:19780/mcp?case_id=case-1&role_id=plaintiff" || server["directTools"] != true {
		t.Fatalf("server = %#v", server)
	}
	if len(state.secretFiles) != 2 {
		t.Fatalf("secret files = %#v", state.secretFiles)
	}
	log := readFakeRuntimeLog(t)
	for _, want := range []string{
		"run --rm --name aar-case-1-plaintiff --network host",
		"agentcourt-pi-sandbox --provider openai-codex --model " + DefaultLawyerModel + " --thinking " + DefaultLawyerThinking + " -e " + lawyersearch.PiExtension + " -e " + defaultPiMCPAdapter + " --mode json -p",
		"/home/user/aar-work-notes.md",
	} {
		if !strings.Contains(log, want) {
			t.Fatalf("runtime log missing %q:\n%s", want, log)
		}
	}
	for _, unwanted := range []string{"OPENAI_API_KEY", lawyersearch.APIKeyEnv} {
		if strings.Contains(log, unwanted) {
			t.Fatalf("runtime log passes %s:\n%s", unwanted, log)
		}
	}
}

func TestStartPiLawyerWithBraveSearch(t *testing.T) {
	state := newPiLawyerTestState(t, lawyerAuthConfig{Mode: "api-key"})
	state.opts.LawyerSearch = lawyersearch.Brave
	if err := state.startPiLawyer(context.Background(), "plaintiff", "19780"); err != nil {
		t.Fatalf("start Pi lawyer: %v", err)
	}
	<-state.processes[0].finished
	settingsDir := filepath.Join(state.opts.OutputDir, "pi-lawyer-plaintiff", ".pi", "agent")
	servers := readJSONMap(t, filepath.Join(settingsDir, "mcp-adapter.json"))["mcpServers"].(map[string]any)
	if _, ok := servers[lawyersearch.BraveServer]; !ok {
		t.Fatalf("servers = %#v", servers)
	}
	log := readFakeRuntimeLog(t)
	if !strings.Contains(log, "-e "+lawyersearch.APIKeyEnv+" ") {
		t.Fatalf("runtime log does not pass %s:\n%s", lawyersearch.APIKeyEnv, log)
	}
	if strings.Contains(log, lawyersearch.PiExtension) {
		t.Fatalf("runtime log loads the hosted search extension:\n%s", log)
	}
}

func TestStartPiLawyerWithAPIKey(t *testing.T) {
	state := newPiLawyerTestState(t, lawyerAuthConfig{Mode: "api-key"})
	if err := state.startPiLawyer(context.Background(), "defendant", "19780"); err != nil {
		t.Fatalf("start Pi lawyer: %v", err)
	}
	<-state.processes[0].finished
	settingsDir := filepath.Join(state.opts.OutputDir, "pi-lawyer-defendant", ".pi", "agent")
	if _, err := os.Stat(filepath.Join(settingsDir, "auth.json")); !os.IsNotExist(err) {
		t.Fatalf("Pi auth file exists: %v", err)
	}
	if readJSONMap(t, filepath.Join(settingsDir, "settings.json"))["defaultProvider"] != "openai" {
		t.Fatalf("settings provider is not openai")
	}
	log := readFakeRuntimeLog(t)
	for _, want := range []string{"-e OPENAI_API_KEY", "--provider openai --model"} {
		if !strings.Contains(log, want) {
			t.Fatalf("runtime log missing %q:\n%s", want, log)
		}
	}
}

func newPiLawyerTestState(t *testing.T, auth lawyerAuthConfig) *runState {
	t.Helper()
	out := t.TempDir()
	logDir := filepath.Join(out, "logs")
	if err := os.MkdirAll(logDir, 0o755); err != nil {
		t.Fatalf("create log dir: %v", err)
	}
	return &runState{
		opts: applyDefaults(Options{
			OutputDir:              out,
			CaseID:                 "case-1",
			PodmanCommand:          fakeContainerRuntime(t, 0, ""),
			PiImage:                "agentcourt-pi-sandbox",
			LawyerInstructionsPath: filepath.Join("..", "..", "agent-instructions", "lawyer.md.tmpl"),
		}),
		logDir:     logDir,
		token:      "token-1",
		lawyerAuth: auth,
		agentErrs:  make(chan error, 4),
	}
}

func assertBuiltinMCPDisabled(t *testing.T, settings map[string]any) {
	t.Helper()
	extensions, ok := settings["extensions"].([]any)
	if !ok || len(extensions) != 1 || extensions[0] != "-builtin:mcp" {
		t.Fatalf("settings extensions = %#v", settings["extensions"])
	}
}

func TestOpenClawAuthArgsForAPIKey(t *testing.T) {
	state := &runState{lawyerAuth: lawyerAuthConfig{Mode: "api-key"}}
	args, prefix, err := state.openClawAuthArgs("plaintiff")
	if err != nil {
		t.Fatalf("auth args: %v", err)
	}
	if prefix != "" {
		t.Fatalf("prefix = %q", prefix)
	}
	if strings.Join(args, "\x00") != "-e\x00OPENAI_API_KEY" {
		t.Fatalf("args = %#v", args)
	}
}

func TestOpenClawAuthArgsForCodex(t *testing.T) {
	out := t.TempDir()
	source := writeCodexAuth(t, t.TempDir(), testNow.Add(240*time.Hour))
	state := &runState{
		opts:       Options{OutputDir: out},
		lawyerAuth: lawyerAuthConfig{Mode: "codex", CodexAuthPath: source},
	}
	args, prefix, err := state.openClawAuthArgs("plaintiff")
	if err != nil {
		t.Fatalf("auth args: %v", err)
	}
	for _, want := range []string{
		"unset OPENAI_API_KEY",
		"CODEX_HOME",
		"tokens.access_token",
		"openclaw models auth paste-token --provider openai --profile-id openai:codex",
		"unset codex_token",
	} {
		if !strings.Contains(prefix, want) {
			t.Fatalf("prefix missing %q:\n%s", want, prefix)
		}
	}
	joined := strings.Join(args, "\n")
	if strings.Contains(joined, "OPENAI_API_KEY") {
		t.Fatalf("args contain OPENAI_API_KEY: %#v", args)
	}
	if !strings.Contains(joined, "CODEX_HOME=/aar-codex") {
		t.Fatalf("args missing CODEX_HOME: %#v", args)
	}
	staged := filepath.Join(out, "openclaw-plaintiff-codex", "auth.json")
	raw, err := os.ReadFile(staged)
	if err != nil {
		t.Fatalf("read staged auth: %v", err)
	}
	if !strings.Contains(string(raw), `"auth_mode"`) {
		t.Fatalf("staged auth = %s", string(raw))
	}
	info, err := os.Stat(staged)
	if err != nil {
		t.Fatalf("stat staged auth: %v", err)
	}
	if info.Mode().Perm() != 0o666 {
		t.Fatalf("staged auth mode = %o", info.Mode().Perm())
	}
	homeInfo, err := os.Stat(filepath.Dir(staged))
	if err != nil {
		t.Fatalf("stat staged auth home: %v", err)
	}
	if homeInfo.Mode().Perm() != 0o777 {
		t.Fatalf("staged auth home mode = %o", homeInfo.Mode().Perm())
	}
	if len(state.secretDirs) != 1 {
		t.Fatalf("secret dirs = %#v", state.secretDirs)
	}
	if err := state.cleanupSecrets(); err != nil {
		t.Fatalf("cleanup secrets: %v", err)
	}
	if _, err := os.Stat(staged); !os.IsNotExist(err) {
		t.Fatalf("staged auth still exists: %v", err)
	}
}

func TestOpenClawAuthArgsForCodexUsesAbsoluteMountPath(t *testing.T) {
	oldCwd, err := os.Getwd()
	if err != nil {
		t.Fatalf("get cwd: %v", err)
	}
	tmp := t.TempDir()
	if err := os.Chdir(tmp); err != nil {
		t.Fatalf("chdir: %v", err)
	}
	t.Cleanup(func() {
		if err := os.Chdir(oldCwd); err != nil {
			t.Fatalf("restore cwd: %v", err)
		}
	})

	source := writeCodexAuth(t, t.TempDir(), testNow.Add(240*time.Hour))
	state := &runState{
		opts:       Options{OutputDir: "relative-out"},
		lawyerAuth: lawyerAuthConfig{Mode: "codex", CodexAuthPath: source},
	}
	args, _, err := state.openClawAuthArgs("plaintiff")
	if err != nil {
		t.Fatalf("auth args: %v", err)
	}
	var mount string
	for i := 0; i+1 < len(args); i++ {
		if args[i] == "-v" {
			mount = args[i+1]
			break
		}
	}
	hostPath := strings.SplitN(mount, ":", 2)[0]
	if !filepath.IsAbs(hostPath) {
		t.Fatalf("mount host path is not absolute: %q", mount)
	}
	if err := state.cleanupSecrets(); err != nil {
		t.Fatalf("cleanup secrets: %v", err)
	}
}

func TestCleanupSecretsRemovesSecretFilesWithoutRemovingPiHome(t *testing.T) {
	home := filepath.Join(t.TempDir(), "pi-C1")
	settingsDir := filepath.Join(home, ".pi", "agent")
	if err := os.MkdirAll(settingsDir, 0o755); err != nil {
		t.Fatalf("create Pi settings dir: %v", err)
	}
	mcpPath := filepath.Join(settingsDir, "mcp-adapter.json")
	authPath := filepath.Join(settingsDir, "auth.json")
	for _, path := range []string{mcpPath, authPath} {
		if err := os.WriteFile(path, []byte("{}"), 0o600); err != nil {
			t.Fatalf("write %s: %v", path, err)
		}
	}
	state := &runState{}
	state.trackSecretFile(mcpPath)
	state.trackSecretFile(authPath)
	state.trackSecretFile(filepath.Join(settingsDir, "missing.json"))
	if err := state.cleanupSecrets(); err != nil {
		t.Fatalf("cleanup secrets: %v", err)
	}
	for _, path := range []string{mcpPath, authPath} {
		if _, err := os.Stat(path); !os.IsNotExist(err) {
			t.Fatalf("secret file still exists %s: %v", path, err)
		}
	}
	if _, err := os.Stat(settingsDir); err != nil {
		t.Fatalf("Pi settings dir was removed: %v", err)
	}
}

func TestEffectiveLawyerTurnTimeoutSeconds(t *testing.T) {
	if got := effectiveLawyerTurnTimeoutSeconds(Options{}); got != DefaultRunLawyerTimeoutSeconds {
		t.Fatalf("default timeout = %d", got)
	}
	if got := effectiveLawyerTurnTimeoutSeconds(Options{LawyerTimeoutSeconds: 123}); got != 123 {
		t.Fatalf("override timeout = %d", got)
	}
}

func openClawConfigPatch(t *testing.T, cmd string) map[string]any {
	t.Helper()
	start := strings.Index(cmd, "\n")
	end := strings.Index(cmd, "\nJSON\n")
	if start < 0 || end < 0 || end <= start {
		t.Fatalf("command does not contain JSON heredoc: %q", cmd)
	}
	var patch map[string]any
	if err := json.Unmarshal([]byte(cmd[start+1:end]), &patch); err != nil {
		t.Fatalf("decode patch: %v", err)
	}
	return patch
}

func TestOpenClawConfigCommandSearchModes(t *testing.T) {
	braveSet := `openclaw mcp set brave "$AAR_BRAVE_MCP_JSON"`
	cases := []struct {
		mode           string
		hostedDisabled bool
		brave          bool
	}{
		{lawyersearch.OpenAI, false, false},
		{lawyersearch.Brave, true, true},
		{lawyersearch.Both, false, true},
	}
	for _, tc := range cases {
		cmd, err := openClawConfigCommand(tc.mode)
		if err != nil {
			t.Fatalf("config command %s: %v", tc.mode, err)
		}
		_, hasTools := openClawConfigPatch(t, cmd)["tools"]
		if hasTools != tc.hostedDisabled {
			t.Fatalf("mode %s: patch has tools = %v", tc.mode, hasTools)
		}
		if strings.Contains(cmd, braveSet) != tc.brave {
			t.Fatalf("mode %s: command = %q", tc.mode, cmd)
		}
	}
	cmd, err := openClawConfigCommand(lawyersearch.Brave)
	if err != nil {
		t.Fatal(err)
	}
	search := openClawConfigPatch(t, cmd)["tools"].(map[string]any)["web"].(map[string]any)["search"].(map[string]any)
	if search["enabled"] != false {
		t.Fatalf("web search = %#v", search)
	}
}

func TestOpenClawConfigCommandEnablesCodex(t *testing.T) {
	cmd, err := openClawConfigCommand(lawyersearch.OpenAI)
	if err != nil {
		t.Fatalf("config command: %v", err)
	}
	patch := openClawConfigPatch(t, cmd)
	codex := patch["plugins"].(map[string]any)["entries"].(map[string]any)["codex"].(map[string]any)
	if len(codex) != 1 || codex["enabled"] != true {
		t.Fatalf("codex entry = %#v", codex)
	}
	if !strings.Contains(cmd, "openclaw config patch --file /tmp/aar-openclaw-config.json") {
		t.Fatalf("command = %q", cmd)
	}
}

func TestOpenClawAgentCommandRetriesOnlyStreamDisconnects(t *testing.T) {
	cmd := openClawAgentCommand("auth-prefix\n", "config-prefix\n", "gpt-5.5", "low", 3600)
	for _, want := range []string{
		"auth-prefix\nconfig-prefix\nopenclaw mcp set",
		`AAR_OPENCLAW_AGENT_ATTEMPTS`,
		`openclaw agent --local --model "gpt-5.5" --thinking "low" --timeout 3600`,
		`grep -q 'stream disconnected before completion'`,
		`exit "$aar_openclaw_status"`,
	} {
		if !strings.Contains(cmd, want) {
			t.Fatalf("command missing %q:\n%s", want, cmd)
		}
	}
}

func TestOpenClawAgentCommandExitStatusAndTrajectory(t *testing.T) {
	for _, agentExit := range []int{0, 7} {
		dir := t.TempDir()
		logPath := filepath.Join(dir, "calls.log")
		fake := fmt.Sprintf("#!/bin/sh\nprintf '%%s\\n' \"$*\" >> %q\nif [ \"$1\" = agent ]; then exit %d; fi\n", logPath, agentExit)
		if err := os.WriteFile(filepath.Join(dir, "openclaw"), []byte(fake), 0o755); err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command("sh", "-c", openClawAgentCommand("", "", "gpt-test", "low", 30))
		cmd.Env = []string{
			"PATH=" + dir + ":/usr/bin:/bin",
			"TMPDIR=" + dir,
			"AAR_MCP_NAME=aar",
			"AAR_MCP_JSON={}",
			"AAR_SESSION_KEY=agent:main:case:plaintiff",
			"AAR_ASSIGNMENT=assignment",
			"AAR_TRAJECTORY_WORKSPACE=/aar-trajectory",
		}
		status := 0
		if err := cmd.Run(); err != nil {
			exitErr, ok := err.(*exec.ExitError)
			if !ok {
				t.Fatal(err)
			}
			status = exitErr.ExitCode()
		}
		if status != agentExit {
			t.Fatalf("exit status = %d, want %d", status, agentExit)
		}
		calls, err := os.ReadFile(logPath)
		if err != nil {
			t.Fatal(err)
		}
		want := "sessions export-trajectory --session-key agent:main:case:plaintiff --workspace /aar-trajectory --output attempt-1"
		if !strings.Contains(string(calls), want) {
			t.Fatalf("agent exit %d: calls missing %q:\n%s", agentExit, want, calls)
		}
	}
}

func TestApplyDefaultsOpenClawStartDelay(t *testing.T) {
	if got := applyDefaults(Options{OpenClawStartDelaySeconds: -1}).OpenClawStartDelaySeconds; got != defaultOpenClawStartDelay {
		t.Fatalf("default start delay = %d", got)
	}
	if got := applyDefaults(Options{OpenClawStartDelaySeconds: 0}).OpenClawStartDelaySeconds; got != 0 {
		t.Fatalf("zero start delay = %d", got)
	}
	if got := applyDefaults(Options{OpenClawStartDelaySeconds: 27}).OpenClawStartDelaySeconds; got != 27 {
		t.Fatalf("override start delay = %d", got)
	}
}

func TestApplyDefaultsRunTurnTimeouts(t *testing.T) {
	opts := applyDefaults(Options{})
	if opts.CouncilTimeoutSeconds != DefaultRunCouncilTimeoutSeconds {
		t.Fatalf("default council timeout = %d", opts.CouncilTimeoutSeconds)
	}
	if opts.LawyerTimeoutSeconds != DefaultRunLawyerTimeoutSeconds {
		t.Fatalf("default lawyer timeout = %d", opts.LawyerTimeoutSeconds)
	}
	opts = applyDefaults(Options{CouncilTimeoutSeconds: 123, LawyerTimeoutSeconds: 456})
	if opts.CouncilTimeoutSeconds != 123 || opts.LawyerTimeoutSeconds != 456 {
		t.Fatalf("timeouts = council %d lawyer %d", opts.CouncilTimeoutSeconds, opts.LawyerTimeoutSeconds)
	}
}

func TestApplyDefaultsOpenClawNetworkHostMCPHost(t *testing.T) {
	opts := applyDefaults(Options{OpenClawNetwork: "host"})
	if opts.DockerMCPHost != "127.0.0.1" {
		t.Fatalf("DockerMCPHost = %q", opts.DockerMCPHost)
	}
	opts = applyDefaults(Options{OpenClawNetwork: "host", DockerMCPHost: "custom"})
	if opts.DockerMCPHost != "custom" {
		t.Fatalf("custom DockerMCPHost = %q", opts.DockerMCPHost)
	}
	opts = applyDefaults(Options{})
	if opts.DockerMCPHost != "host.docker.internal" {
		t.Fatalf("default DockerMCPHost = %q", opts.DockerMCPHost)
	}
}

func TestOpenClawDockerRunArgsNetworkHost(t *testing.T) {
	args := openClawDockerRunArgs(Options{OpenClawNetwork: "host"}, "aar-test")
	joined := strings.Join(args, "\n")
	for _, want := range []string{"run", "--rm", "--name\naar-test", "--network\nhost"} {
		if !strings.Contains(joined, want) {
			t.Fatalf("args missing %q: %#v", want, args)
		}
	}
	if strings.Contains(joined, "host.docker.internal") {
		t.Fatalf("host-network args contain add-host: %#v", args)
	}
}

func TestValidateOptionsRejectsInvalidOpenClawNetwork(t *testing.T) {
	dir := t.TempDir()
	instruction := filepath.Join(dir, "instruction.md")
	if err := os.WriteFile(instruction, []byte("instruction"), 0o600); err != nil {
		t.Fatal(err)
	}
	t.Setenv("OPENROUTER_API_KEY", "key")
	opts := Options{
		ComplaintPath:           "complaint.md",
		OutputDir:               dir,
		CaseID:                  "case",
		AutoLawyers:             DefaultAutoLawyers,
		PlaintiffLawyerAgent:    LawyerAgentPi,
		DefendantLawyerAgent:    LawyerAgentOpenClaw,
		CouncilOutputLimitBytes: 1,
		LawyerInstructionsPath:  instruction,
		RemoteLawyerSkillPath:   instruction,
		CouncilInstructionsPath: instruction,
		OpenClawNetwork:         "bridge",
		LawyerSearch:            DefaultLawyerSearch,
	}
	err := validateOptions(opts)
	if err == nil || !strings.Contains(err.Error(), "invalid OpenClaw network") {
		t.Fatalf("validateOptions error = %v", err)
	}
	opts.OpenClawNetwork = ""
	if err := validateOptions(opts); err != nil {
		t.Fatalf("validateOptions error = %v", err)
	}
	t.Setenv(lawyersearch.APIKeyEnv, "")
	opts.LawyerSearch = lawyersearch.Brave
	err = validateOptions(opts)
	if err == nil || !strings.Contains(err.Error(), lawyersearch.APIKeyEnv) {
		t.Fatalf("validateOptions search error = %v", err)
	}
	opts.LawyerSearch = DefaultLawyerSearch
	opts.DefendantLawyerAgent = "codex"
	err = validateOptions(opts)
	if err == nil || !strings.Contains(err.Error(), `invalid lawyer agent "codex"`) {
		t.Fatalf("validateOptions agent error = %v", err)
	}
}

func TestApplyDefaultsCouncilOutputLimit(t *testing.T) {
	if got := applyDefaults(Options{}).CouncilOutputLimitBytes; got != DefaultCouncilOutputLimitBytes {
		t.Fatalf("default council output limit = %d", got)
	}
	if got := applyDefaults(Options{CouncilOutputLimitBytes: 123}).CouncilOutputLimitBytes; got != 123 {
		t.Fatalf("council output limit override = %d", got)
	}
}

func TestPiRunArgsIncludesContainerName(t *testing.T) {
	opts := applyDefaults(Options{PiImage: "agentcourt-pi-sandbox"})
	args := piRunArgs(opts, "aar-case-1-c1", "/srv/out/pi-C1", []string{"OPENROUTER_API_KEY"}, []string{"--provider", "openrouter", "--model", "model-1"}, "instructions")
	got := "\x00" + strings.Join(args, "\x00") + "\x00"
	for _, want := range []string{
		"\x00run\x00",
		"\x00--rm\x00",
		"\x00--name\x00aar-case-1-c1\x00",
		"\x00--network\x00host\x00",
		"\x00-e\x00OPENROUTER_API_KEY\x00",
		"\x00-v\x00/srv/out/pi-C1:/home/user\x00",
		"\x00agentcourt-pi-sandbox\x00--provider\x00openrouter\x00--model\x00model-1\x00-e\x00/opt/pi-extensions/pi-mcp-adapter/node_modules/pi-mcp-adapter\x00--mode\x00json\x00-p\x00instructions\x00",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("Pi args missing %q in %#v", want, args)
		}
	}
}

func TestCouncilProcessOutputSizeCountsLogs(t *testing.T) {
	dir := t.TempDir()
	stdoutPath := filepath.Join(dir, "pi-C1.stdout")
	stderrPath := filepath.Join(dir, "pi-C1.stderr")
	if err := os.WriteFile(stdoutPath, []byte("abcdef"), 0o644); err != nil {
		t.Fatalf("write stdout: %v", err)
	}
	if err := os.WriteFile(stderrPath, []byte("xyz"), 0o644); err != nil {
		t.Fatalf("write stderr: %v", err)
	}
	size, err := councilProcessOutputSize(&processRecord{
		name:       "pi-C1",
		stdoutPath: stdoutPath,
		stderrPath: stderrPath,
	})
	if err != nil {
		t.Fatalf("council process output size: %v", err)
	}
	if size.Stdout != 6 || size.Stderr != 3 || size.Total != 9 {
		t.Fatalf("size = %#v", size)
	}
}

func TestCouncilProcessOutputSizeUsesStdoutCounter(t *testing.T) {
	dir := t.TempDir()
	stdoutPath := filepath.Join(dir, "pi-C1.stdout")
	stderrPath := filepath.Join(dir, "pi-C1.stderr")
	if err := os.WriteFile(stdoutPath, []byte("abc"), 0o644); err != nil {
		t.Fatalf("write stdout: %v", err)
	}
	if err := os.WriteFile(stderrPath, []byte("xy"), 0o644); err != nil {
		t.Fatalf("write stderr: %v", err)
	}
	var out bytes.Buffer
	counter := newProcessOutputCounter(&out)
	if _, err := counter.Write([]byte("abcdef")); err != nil {
		t.Fatalf("write counter: %v", err)
	}
	size, err := councilProcessOutputSize(&processRecord{
		name:          "pi-C1",
		stdoutPath:    stdoutPath,
		stderrPath:    stderrPath,
		stdoutCounter: counter,
	})
	if err != nil {
		t.Fatalf("council process output size: %v", err)
	}
	if size.Stdout != 6 || size.Stderr != 2 || size.Total != 8 {
		t.Fatalf("size = %#v", size)
	}
}

func TestCouncilAgentProcessErrorExtractsJSONErrorMessage(t *testing.T) {
	dir := t.TempDir()
	stdoutPath := filepath.Join(dir, "pi-C1.stdout")
	stderrPath := filepath.Join(dir, "pi-C1.stderr")
	const message = "404 No endpoints found for anthropic/claude-opus-4.6-fast."
	line := fmt.Sprintf(`{"type":"message_start","message":{"stopReason":"error","errorMessage":%q}}`+"\n", message)
	if err := os.WriteFile(stdoutPath, []byte(line), 0o644); err != nil {
		t.Fatalf("write stdout: %v", err)
	}
	if err := os.WriteFile(stderrPath, nil, 0o644); err != nil {
		t.Fatalf("write stderr: %v", err)
	}
	got, details := councilAgentProcessError(&processRecord{
		name:       "pi-C1",
		stdoutPath: stdoutPath,
		stderrPath: stderrPath,
	})
	if got != message {
		t.Fatalf("agent error = %q", got)
	}
	if details["agent_error_stream"] != "stdout" || details["agent_error"] != message {
		t.Fatalf("details = %#v", details)
	}
}

func TestMonitorCouncilOutputKillsProcessOverLimit(t *testing.T) {
	dir := t.TempDir()
	stdoutPath := filepath.Join(dir, "pi-C1.stdout")
	stderrPath := filepath.Join(dir, "pi-C1.stderr")
	stdout, err := os.Create(stdoutPath)
	if err != nil {
		t.Fatalf("create stdout: %v", err)
	}
	stderr, err := os.Create(stderrPath)
	if err != nil {
		t.Fatalf("create stderr: %v", err)
	}
	if _, err := stdout.WriteString("abcdef"); err != nil {
		t.Fatalf("write stdout: %v", err)
	}
	cmd := exec.Command("sleep", "60")
	cmd.Stdout = stdout
	cmd.Stderr = stderr
	if err := cmd.Start(); err != nil {
		t.Fatalf("start sleep: %v", err)
	}
	proc := &processRecord{
		name:        "pi-C1",
		kind:        "podman",
		command:     cmd,
		done:        make(chan processExit, 1),
		stopCommand: fakeContainerRuntime(t, 0, ""),
		stopName:    "aar-case-1-c1",
		stdoutPath:  stdoutPath,
		stderrPath:  stderrPath,
		finished:    make(chan struct{}),
	}
	go func() {
		exit := processExit{
			waitErr:   cmd.Wait(),
			stdoutErr: stdout.Close(),
			stderrErr: stderr.Close(),
		}
		proc.markExited()
		proc.done <- exit
	}()
	t.Cleanup(func() {
		if !proc.isExited() {
			_ = cmd.Process.Kill()
			<-proc.finished
		}
	})

	state := &runState{
		opts:      Options{CouncilOutputLimitBytes: 5},
		agentErrs: make(chan error, 1),
	}
	state.monitorCouncilOutput(context.Background(), proc, councilProcessTarget{
		memberID:      "C1",
		opportunityID: "deliberation:1:C1",
	}, 10*time.Millisecond)
	select {
	case <-proc.finished:
	case err := <-state.agentErrs:
		t.Fatalf("agent error: %v", err)
	case <-time.After(2 * time.Second):
		t.Fatalf("process was not killed")
	}
	reason, message, details := proc.forcedFailure()
	if reason != councilFailureOutputLimit {
		t.Fatalf("forced reason = %q", reason)
	}
	if !strings.Contains(message, "exceeded the output limit") {
		t.Fatalf("message = %q", message)
	}
	if details["output_bytes"] != int64(6) || details["output_limit_bytes"] != int64(5) {
		t.Fatalf("details = %#v", details)
	}
	assertFakeRuntimeLog(t, "container rm -f aar-case-1-c1")
}

func TestStopAgentsRemovesNamedContainerAfterClientExit(t *testing.T) {
	dir := t.TempDir()
	stdoutPath := filepath.Join(dir, "client.stdout")
	stderrPath := filepath.Join(dir, "client.stderr")
	stdout, err := os.Create(stdoutPath)
	if err != nil {
		t.Fatalf("create stdout: %v", err)
	}
	stderr, err := os.Create(stderrPath)
	if err != nil {
		t.Fatalf("create stderr: %v", err)
	}
	cmd := exec.Command("true")
	cmd.Stdout = stdout
	cmd.Stderr = stderr
	if err := cmd.Start(); err != nil {
		t.Fatalf("start true: %v", err)
	}
	proc := &processRecord{
		name:        "pi-C4",
		kind:        "podman",
		command:     cmd,
		done:        make(chan processExit, 1),
		stopCommand: fakeContainerRuntime(t, 0, ""),
		stopName:    "aar-case-1-c4",
		stdoutPath:  stdoutPath,
		stderrPath:  stderrPath,
		finished:    make(chan struct{}),
	}
	go func() {
		exit := processExit{
			waitErr:   cmd.Wait(),
			stdoutErr: stdout.Close(),
			stderrErr: stderr.Close(),
		}
		proc.markExited()
		proc.done <- exit
	}()
	select {
	case <-proc.finished:
	case <-time.After(2 * time.Second):
		t.Fatalf("process did not exit")
	}
	state := &runState{processes: []*processRecord{proc}}
	if err := state.stopAgents(); err != nil {
		t.Fatalf("stopAgents returned error: %v", err)
	}
	assertFakeRuntimeLog(t, "container rm -f aar-case-1-c4")
}

func TestContainerRemovalMissingOutput(t *testing.T) {
	for _, message := range []string{
		"Error response from daemon: No such container: aar-case-1-c1",
		"Error: no container with name or ID \"aar-case-1-c1\" found: no such container",
		"container aar-case-1-c1 does not exist",
	} {
		if !containerRemovalMissingOutput(message) {
			t.Fatalf("missing container output not recognized: %q", message)
		}
	}
	if containerRemovalMissingOutput("permission denied") {
		t.Fatalf("unexpected missing-container match")
	}
}

func TestStopAgentsWaitsForProcessExit(t *testing.T) {
	dir := t.TempDir()
	stdoutPath := filepath.Join(dir, "pi-C1.stdout")
	stderrPath := filepath.Join(dir, "pi-C1.stderr")
	stdout, err := os.Create(stdoutPath)
	if err != nil {
		t.Fatalf("create stdout: %v", err)
	}
	stderr, err := os.Create(stderrPath)
	if err != nil {
		t.Fatalf("create stderr: %v", err)
	}
	cmd := exec.Command("sleep", "60")
	cmd.Stdout = stdout
	cmd.Stderr = stderr
	if err := cmd.Start(); err != nil {
		t.Fatalf("start sleep: %v", err)
	}
	proc := &processRecord{
		name:       "pi-C1",
		kind:       "podman",
		command:    cmd,
		done:       make(chan processExit, 1),
		stdoutPath: stdoutPath,
		stderrPath: stderrPath,
		finished:   make(chan struct{}),
	}
	go func() {
		exit := processExit{
			waitErr:   cmd.Wait(),
			stdoutErr: stdout.Close(),
			stderrErr: stderr.Close(),
		}
		proc.markExited()
		proc.done <- exit
	}()
	t.Cleanup(func() {
		if !proc.isExited() {
			_ = cmd.Process.Kill()
			<-proc.finished
		}
	})

	state := &runState{processes: []*processRecord{proc}}
	if err := state.stopAgents(); err != nil {
		t.Fatalf("stopAgents returned error: %v", err)
	}
	select {
	case <-proc.finished:
	default:
		t.Fatalf("stopAgents returned before the process finished")
	}
}

func fakeContainerRuntime(t *testing.T, exitCode int, output string) string {
	t.Helper()
	dir := t.TempDir()
	logPath := filepath.Join(dir, "runtime.log")
	t.Setenv("FAKE_CONTAINER_RUNTIME_LOG", logPath)
	t.Setenv("FAKE_CONTAINER_RUNTIME_EXIT", fmt.Sprintf("%d", exitCode))
	t.Setenv("FAKE_CONTAINER_RUNTIME_OUTPUT", output)
	path := filepath.Join(dir, "container-runtime")
	script := `#!/bin/sh
printf '%s\n' "$*" >> "$FAKE_CONTAINER_RUNTIME_LOG"
if [ -n "$FAKE_CONTAINER_RUNTIME_OUTPUT" ]; then
    printf '%s\n' "$FAKE_CONTAINER_RUNTIME_OUTPUT" >&2
fi
exit "$FAKE_CONTAINER_RUNTIME_EXIT"
`
	if err := os.WriteFile(path, []byte(script), 0o755); err != nil {
		t.Fatalf("write fake runtime: %v", err)
	}
	return path
}

func assertFakeRuntimeLog(t *testing.T, want string) {
	t.Helper()
	if got := readFakeRuntimeLog(t); got != want {
		t.Fatalf("runtime log = %q, want %q", got, want)
	}
}

func readFakeRuntimeLog(t *testing.T) string {
	t.Helper()
	raw, err := os.ReadFile(os.Getenv("FAKE_CONTAINER_RUNTIME_LOG"))
	if err != nil {
		t.Fatalf("read fake runtime log: %v", err)
	}
	return strings.TrimSpace(string(raw))
}

func TestPiMessageUpdateTailFilterCompactsAccumulatedThinking(t *testing.T) {
	var filter piMessageUpdateTailFilter
	first := []byte(`{"type":"message_update","assistantMessageEvent":{"type":"thinking_start","contentIndex":0,"partial":{"responseId":"r1","content":[{"type":"thinking","thinking":"abc","thinkingSignature":"reasoning"}]}},"message":{"responseId":"r1","content":[{"type":"thinking","thinking":"abc","thinkingSignature":"reasoning"}]}}`)
	if got := filter.filterLine(first); string(got) != string(first) {
		t.Fatalf("first update changed:\n%s", got)
	}
	second := []byte(`{"type":"message_update","assistantMessageEvent":{"type":"thinking_delta","contentIndex":0,"delta":"def","partial":{"responseId":"r1","content":[{"type":"thinking","thinking":"abcdef","thinkingSignature":"reasoning"}]}},"message":{"responseId":"r1","content":[{"type":"thinking","thinking":"abcdef","thinkingSignature":"reasoning"}]}}`)
	got := filter.filterLine(second)
	if string(got) == string(second) {
		t.Fatalf("second update was not compacted")
	}

	var event map[string]any
	if err := json.Unmarshal(got, &event); err != nil {
		t.Fatalf("unmarshal filtered event: %v", err)
	}
	logFilter, ok := event["aar_log_filter"].(map[string]any)
	if !ok {
		t.Fatalf("missing aar_log_filter: %#v", event)
	}
	if logFilter["message"] != repeatedMessageUpdateLogFilterMessage {
		t.Fatalf("filter message = %#v", logFilter["message"])
	}
	if logFilter["dropped_prefix_bytes"] != float64(3) || logFilter["tail_bytes"] != float64(3) {
		t.Fatalf("filter details = %#v", logFilter)
	}

	assistantEvent, ok := piMapValue(event["assistantMessageEvent"])
	if !ok {
		t.Fatalf("missing assistantMessageEvent")
	}
	partial, ok := piMapValue(assistantEvent["partial"])
	if !ok {
		t.Fatalf("missing partial")
	}
	_, value, ok := piContentString(partial, 0)
	if !ok || value != "def" {
		t.Fatalf("partial content = %q, %v", value, ok)
	}
	message, ok := piMapValue(event["message"])
	if !ok {
		t.Fatalf("missing message")
	}
	_, value, ok = piContentString(message, 0)
	if !ok || value != "def" {
		t.Fatalf("message content = %q, %v", value, ok)
	}
}

func TestPiMessageUpdateTailFilterLeavesNonPrefixUpdate(t *testing.T) {
	var filter piMessageUpdateTailFilter
	first := []byte(`{"type":"message_update","assistantMessageEvent":{"type":"thinking_start","contentIndex":0,"partial":{"responseId":"r1","content":[{"type":"thinking","thinking":"abc"}]}}}`)
	second := []byte(`{"type":"message_update","assistantMessageEvent":{"type":"thinking_delta","contentIndex":0,"partial":{"responseId":"r1","content":[{"type":"thinking","thinking":"zabc"}]}}}`)
	_ = filter.filterLine(first)
	if got := filter.filterLine(second); string(got) != string(second) {
		t.Fatalf("non-prefix update changed:\n%s", got)
	}
}

func TestPiTailLogWriterHandlesChunkedLines(t *testing.T) {
	var out bytes.Buffer
	writer := newPiTailLogWriter(&out)
	first := `{"type":"message_update","assistantMessageEvent":{"type":"thinking_start","contentIndex":0,"partial":{"responseId":"r1","content":[{"type":"thinking","thinking":"abc"}]}}}`
	second := `{"type":"message_update","assistantMessageEvent":{"type":"thinking_delta","contentIndex":0,"partial":{"responseId":"r1","content":[{"type":"thinking","thinking":"abcdef"}]}}}`
	raw := []byte(first + "\n" + second + "\n")
	if _, err := writer.Write(raw[:17]); err != nil {
		t.Fatalf("write first chunk: %v", err)
	}
	if _, err := writer.Write(raw[17:]); err != nil {
		t.Fatalf("write second chunk: %v", err)
	}
	if err := writer.Flush(); err != nil {
		t.Fatalf("flush: %v", err)
	}
	got := out.String()
	if !strings.Contains(got, repeatedMessageUpdateLogFilterMessage) {
		t.Fatalf("filtered log missing marker:\n%s", got)
	}
	if !strings.Contains(got, `"thinking":"def"`) {
		t.Fatalf("filtered log missing tail content:\n%s", got)
	}
	if !strings.Contains(got, first) {
		t.Fatalf("first line changed:\n%s", got)
	}
}

func TestPiTailLogWriterCounterCountsFilteredBytes(t *testing.T) {
	var out bytes.Buffer
	counter := newProcessOutputCounter(&out)
	writer := newPiTailLogWriter(counter)
	prefix := strings.Repeat("a", 4096)
	first := fmt.Sprintf(`{"type":"message_update","assistantMessageEvent":{"type":"thinking_start","contentIndex":0,"partial":{"responseId":"r1","content":[{"type":"thinking","thinking":%q}]}}}`, prefix)
	second := fmt.Sprintf(`{"type":"message_update","assistantMessageEvent":{"type":"thinking_delta","contentIndex":0,"partial":{"responseId":"r1","content":[{"type":"thinking","thinking":%q}]}}}`, prefix+"def")
	raw := []byte(first + "\n" + second + "\n")
	if _, err := writer.Write(raw); err != nil {
		t.Fatalf("write raw log: %v", err)
	}
	if err := writer.Flush(); err != nil {
		t.Fatalf("flush log: %v", err)
	}
	if counter.Size() != int64(out.Len()) {
		t.Fatalf("counter size = %d, log size = %d", counter.Size(), out.Len())
	}
	if counter.Size() >= int64(len(raw)) {
		t.Fatalf("counter counted raw bytes: counter=%d raw=%d", counter.Size(), len(raw))
	}
}

func TestAutoLawyerRoles(t *testing.T) {
	tests := []struct {
		mode string
		want string
	}{
		{mode: "both", want: "plaintiff,defendant"},
		{mode: "plaintiff", want: "plaintiff"},
		{mode: "defendant", want: "defendant"},
	}
	for _, tc := range tests {
		got, err := autoLawyerRoles(tc.mode)
		if err != nil {
			t.Fatalf("%s: %v", tc.mode, err)
		}
		if strings.Join(got, ",") != tc.want {
			t.Fatalf("%s roles = %#v", tc.mode, got)
		}
	}
	if _, err := autoLawyerRoles("none"); err == nil {
		t.Fatalf("expected invalid mode error")
	}
	if got := strings.Join(manualLawyerRoles("defendant"), ","); got != "plaintiff" {
		t.Fatalf("manual roles = %q", got)
	}
}

func TestPublicMCPBaseAndManualAddressValidation(t *testing.T) {
	base, err := publicMCPBase("http://aar.example:8001/", "0.0.0.0:1234")
	if err != nil {
		t.Fatalf("public base: %v", err)
	}
	if base != "http://aar.example:8001" {
		t.Fatalf("base = %q", base)
	}
	if err := validateManualLawyerAddress("", "0.0.0.0:1234"); err == nil {
		t.Fatalf("expected wildcard listen error")
	}
	if err := validateManualLawyerAddress("", "192.0.2.10:1234"); err != nil {
		t.Fatalf("non-wildcard listen: %v", err)
	}
}

func TestWriteRemoteLawyerSkill(t *testing.T) {
	dir := t.TempDir()
	templatePath := filepath.Join(dir, "remote.md.tmpl")
	if err := os.WriteFile(templatePath, []byte("case={{.CaseID}} role={{.RoleID}} server={{.MCPServer}} url={{.MCPURL}} json={{.MCPJSON}}\n"), 0o644); err != nil {
		t.Fatalf("write template: %v", err)
	}
	state := &runState{
		opts: Options{
			CaseID:                "case-1",
			OutputDir:             dir,
			RemoteLawyerSkillPath: templatePath,
		},
		mcpPublicBase: "http://aar.example:8001",
		token:         "token-1",
	}
	if err := state.writeRemoteLawyerSkill("plaintiff"); err != nil {
		t.Fatalf("write remote skill: %v", err)
	}
	path := filepath.Join(dir, "openclaw-plaintiff-lawyer-skill.md")
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read skill: %v", err)
	}
	text := string(raw)
	for _, want := range []string{"case=case-1", "role=plaintiff", "http://aar.example:8001/mcp?case_id=case-1&role_id=plaintiff", "Bearer token-1"} {
		if !strings.Contains(text, want) {
			t.Fatalf("skill missing %q: %s", want, text)
		}
	}
	info, err := os.Stat(path)
	if err != nil {
		t.Fatalf("stat skill: %v", err)
	}
	if info.Mode().Perm() != 0o600 {
		t.Fatalf("skill mode = %o", info.Mode().Perm())
	}
}

func TestWriteRunSummaryIncludesOpenClawStartDelay(t *testing.T) {
	dir := t.TempDir()
	if err := writeRunSummary(dir, proceeding.Result{
		CaseID: "case-1",
		RunID:  "run-1",
		Status: "ok",
	}, Options{OpenClawStartDelaySeconds: 15, AutoLawyers: "defendant", MCPPublicBaseURL: "http://aar.example:8001"}); err != nil {
		t.Fatalf("write run summary: %v", err)
	}
	summary := readJSONMap(t, filepath.Join(dir, "local-run.json"))
	if summary["openclaw_lawyer_start_delay_seconds"] != float64(15) {
		t.Fatalf("summary = %#v", summary)
	}
	if summary["auto_lawyers"] != "defendant" || summary["mcp_public_base_url"] != "http://aar.example:8001" {
		t.Fatalf("summary = %#v", summary)
	}
}

func TestOutputSubdirReturnsAbsolutePath(t *testing.T) {
	got, err := outputSubdir("relative-out", "pi-C1")
	if err != nil {
		t.Fatalf("output subdir: %v", err)
	}
	if !filepath.IsAbs(got) {
		t.Fatalf("path is not absolute: %q", got)
	}
	if !strings.HasSuffix(got, filepath.Join("relative-out", "pi-C1")) {
		t.Fatalf("path = %q", got)
	}
}

func TestResolveListenAddrAllocatesPort(t *testing.T) {
	addr, err := resolveListenAddr("0.0.0.0:0", "127.0.0.1")
	if err != nil {
		t.Fatalf("resolve listen addr: %v", err)
	}
	host, port, err := net.SplitHostPort(addr)
	if err != nil {
		t.Fatalf("split listen addr: %v", err)
	}
	if host != "0.0.0.0" || port == "0" || port == "" {
		t.Fatalf("addr = %q", addr)
	}
}

func TestContainerNameSanitizesAndBounds(t *testing.T) {
	got := containerName("AAR/case with spaces and @ symbols " + strings.Repeat("x", 100))
	if len(got) > 63 {
		t.Fatalf("container name length = %d", len(got))
	}
	if strings.ContainsAny(got, "/ @") {
		t.Fatalf("container name = %q", got)
	}
}

func readJSONMap(t *testing.T, path string) map[string]any {
	t.Helper()
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	var out map[string]any
	if err := json.Unmarshal(raw, &out); err != nil {
		t.Fatalf("decode %s: %v", path, err)
	}
	return out
}

func writeCodexAuth(t *testing.T, dir string, expires time.Time) string {
	t.Helper()
	claims, err := json.Marshal(map[string]any{
		"exp":                         expires.Unix(),
		"https://api.openai.com/auth": map[string]any{"chatgpt_account_id": "account-1"},
	})
	if err != nil {
		t.Fatalf("marshal token claims: %v", err)
	}
	raw, err := json.Marshal(map[string]any{
		"auth_mode": "chatgpt",
		"tokens": map[string]any{
			"access_token":  "eyJhbGciOiJSUzI1NiJ9." + base64.RawURLEncoding.EncodeToString(claims) + ".c2ln",
			"refresh_token": "refresh-1",
			"account_id":    "account-1",
		},
	})
	if err != nil {
		t.Fatalf("marshal Codex auth: %v", err)
	}
	path := filepath.Join(dir, "auth.json")
	if err := os.WriteFile(path, raw, 0o600); err != nil {
		t.Fatalf("write Codex auth: %v", err)
	}
	return path
}
