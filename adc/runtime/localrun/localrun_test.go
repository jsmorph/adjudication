package localrun

import (
	"context"
	"encoding/base64"
	"encoding/json"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"

	"adjudication/common/codexauth"
	"adjudication/common/lawyersearch"
	"adjudication/common/modelrequest"
)

func TestMCPURLIncludesCaseRoleAndPrincipal(t *testing.T) {
	t.Parallel()

	raw := mcpURL("http://127.0.0.1:8001/", "case 1", map[string]string{
		"role_id":      "juror",
		"principal_id": "J1",
	})
	parsed, err := url.Parse(raw)
	if err != nil {
		t.Fatalf("parse MCP URL: %v", err)
	}
	if parsed.Scheme != "http" || parsed.Host != "127.0.0.1:8001" || parsed.Path != "/mcp" {
		t.Fatalf("URL = %q", raw)
	}
	values := parsed.Query()
	if values.Get("case_id") != "case 1" {
		t.Fatalf("case_id = %q", values.Get("case_id"))
	}
	if values.Get("role_id") != "juror" {
		t.Fatalf("role_id = %q", values.Get("role_id"))
	}
	if values.Get("principal_id") != "J1" {
		t.Fatalf("principal_id = %q", values.Get("principal_id"))
	}
}

func TestAutoLawyerRoles(t *testing.T) {
	t.Parallel()

	cases := map[string][]string{
		"both":      {"plaintiff", "defendant"},
		"plaintiff": {"plaintiff"},
		"defendant": {"defendant"},
	}
	for mode, want := range cases {
		got, err := autoLawyerRoles(mode)
		if err != nil {
			t.Fatalf("autoLawyerRoles(%q): %v", mode, err)
		}
		if len(got) != len(want) {
			t.Fatalf("autoLawyerRoles(%q) len = %d, want %d", mode, len(got), len(want))
		}
		for i := range want {
			if got[i] != want[i] {
				t.Fatalf("autoLawyerRoles(%q)[%d] = %q, want %q", mode, i, got[i], want[i])
			}
		}
	}
	if _, err := autoLawyerRoles("none"); err == nil {
		t.Fatalf("autoLawyerRoles accepted invalid mode")
	}
}

func TestOpenClawCodexAuthCommandImportsAccessToken(t *testing.T) {
	t.Parallel()

	cmd := openClawCodexAuthCommand()
	for _, want := range []string{
		"unset OPENAI_API_KEY",
		"CODEX_HOME",
		"auth.json",
		"tokens.access_token",
		"openclaw models auth paste-token --provider openai --profile-id openai:codex",
		"unset codex_token",
	} {
		if !strings.Contains(cmd, want) {
			t.Fatalf("auth command missing %q:\n%s", want, cmd)
		}
	}
}

func TestStageOpenClawCodexAuthUsesContainerReadableModes(t *testing.T) {
	t.Parallel()

	root := t.TempDir()
	authPath := filepath.Join(root, "auth.json")
	if err := os.WriteFile(authPath, []byte(`{"tokens":{"access_token":"token-1"}}`), 0o600); err != nil {
		t.Fatalf("write auth: %v", err)
	}
	state := &runState{
		opts: Options{
			OutputDir: root,
		},
		lawyerAuth: lawyerAuthConfig{
			Mode:          "codex",
			CodexAuthPath: authPath,
		},
	}
	home, err := state.stageOpenClawCodexAuth("plaintiff")
	if err != nil {
		t.Fatalf("stage auth: %v", err)
	}
	homeInfo, err := os.Stat(home)
	if err != nil {
		t.Fatalf("stat home: %v", err)
	}
	if got := homeInfo.Mode().Perm(); got != 0o777 {
		t.Fatalf("home mode = %o, want 777", got)
	}
	authInfo, err := os.Stat(filepath.Join(home, "auth.json"))
	if err != nil {
		t.Fatalf("stat staged auth: %v", err)
	}
	if got := authInfo.Mode().Perm(); got != 0o666 {
		t.Fatalf("auth mode = %o, want 666", got)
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
	args := openClawDockerRunArgs(Options{OpenClawNetwork: "host"}, "adc-test")
	joined := strings.Join(args, "\n")
	for _, want := range []string{"run", "--rm", "--name\nadc-test", "--network\nhost"} {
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
	file := filepath.Join(dir, "input.md")
	if err := os.WriteFile(file, []byte("input"), 0o600); err != nil {
		t.Fatal(err)
	}
	t.Setenv("OPENROUTER_API_KEY", "key")
	opts := Options{
		ScenarioPath:           file,
		OutputDir:              dir,
		CaseID:                 "case",
		JurorPersonasPath:      file,
		AutoLawyers:            DefaultAutoLawyers,
		PlaintiffLawyerAgent:   LawyerAgentPi,
		DefendantLawyerAgent:   LawyerAgentOpenClaw,
		LawyerInstructionsPath: file,
		RemoteLawyerSkillPath:  file,
		JurorInstructionsPath:  file,
		OpenClawNetwork:        "bridge",
		LawyerSearch:           DefaultLawyerSearch,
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

func TestIsConnectionRefused(t *testing.T) {
	t.Parallel()

	err := &url.Error{
		Op:  "Get",
		URL: "http://127.0.0.1:1/roleapi/v1/status",
		Err: &os.SyscallError{Syscall: "connect", Err: syscall.ECONNREFUSED},
	}
	if !isConnectionRefused(err) {
		t.Fatalf("isConnectionRefused returned false for ECONNREFUSED")
	}
	if isConnectionRefused(os.ErrNotExist) {
		t.Fatalf("isConnectionRefused returned true for unrelated error")
	}
}

func TestWritePiConfigUsesFullOpenRouterSpec(t *testing.T) {
	t.Parallel()

	spec, err := modelrequest.ParseJSON([]byte(`{
		"endpoint":"openrouter",
		"model":"anthropic/claude-3.5-sonnet",
		"provider":{"only":["deepinfra"],"allow_fallbacks":false,"require_parameters":true,"quantizations":["bf16"]},
		"persona":"personas/j1.txt"
	}`))
	if err != nil {
		t.Fatalf("parse request spec: %v", err)
	}
	home := t.TempDir()
	model, maxOutputTokens, err := writePiConfig(home, activeJurorOpportunity{
		principalID: "J1",
		requestSpec: &spec,
	})
	if err != nil {
		t.Fatalf("writePiConfig: %v", err)
	}
	if model != "anthropic/claude-3.5-sonnet" {
		t.Fatalf("model = %q", model)
	}
	settings := readJSONMap(t, filepath.Join(home, ".pi", "agent", "settings.json"))
	if settings["defaultProvider"] != "openrouter" || settings["defaultModel"] != model {
		t.Fatalf("settings = %#v", settings)
	}
	assertBuiltinMCPDisabled(t, settings)

	models := readJSONMap(t, filepath.Join(home, ".pi", "agent", "models.json"))
	openrouter := models["providers"].(map[string]any)["openrouter"].(map[string]any)
	entries := openrouter["models"].([]any)
	entry := entries[0].(map[string]any)
	if maxOutputTokens != piJurorMaxOutputTokens || entry["maxTokens"].(float64) != float64(piJurorMaxOutputTokens) {
		t.Fatalf("maxTokens = %#v", entry["maxTokens"])
	}
	routing := entry["compat"].(map[string]any)["openRouterRouting"].(map[string]any)
	if routing["allow_fallbacks"] != false {
		t.Fatalf("allow_fallbacks = %#v", routing["allow_fallbacks"])
	}
	if routing["require_parameters"] != true {
		t.Fatalf("require_parameters = %#v", routing["require_parameters"])
	}
	if routing["only"].([]any)[0].(string) != "deepinfra" {
		t.Fatalf("provider.only = %#v", routing["only"])
	}
	if routing["quantizations"].([]any)[0].(string) != "bf16" {
		t.Fatalf("provider.quantizations = %#v", routing["quantizations"])
	}
}

func TestWritePiMCPConfigWritesAdapterConfig(t *testing.T) {
	for _, directTools := range []bool{false, true} {
		dir := t.TempDir()
		state := &runState{token: "token-1"}
		if err := state.writePiMCPConfig(dir, "adc", "http://127.0.0.1:8001/mcp?case_id=c&role_id=juror&principal_id=J1", directTools, false); err != nil {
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
		server := config["mcpServers"].(map[string]any)["adc"].(map[string]any)
		if server["url"] != "http://127.0.0.1:8001/mcp?case_id=c&role_id=juror&principal_id=J1" {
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
	if err := state.writePiMCPConfig(dir, "adc", "http://127.0.0.1:8001/mcp?case_id=c&role_id=plaintiff", true, true); err != nil {
		t.Fatalf("write Pi MCP config: %v", err)
	}
	servers := readJSONMap(t, filepath.Join(dir, "mcp-adapter.json"))["mcpServers"].(map[string]any)
	if _, ok := servers["adc"]; !ok {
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

func TestOpenClawAgentCommandExitStatusAndTrajectory(t *testing.T) {
	for _, agentExit := range []int{0, 7} {
		dir := t.TempDir()
		logPath := filepath.Join(dir, "calls.log")
		fake := "#!/bin/sh\nprintf '%s\\n' \"$*\" >> '" + logPath + "'\nif [ \"$1\" = agent ]; then exit " + strconv.Itoa(agentExit) + "; fi\n"
		if err := os.WriteFile(filepath.Join(dir, "openclaw"), []byte(fake), 0o755); err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command("sh", "-c", openClawAgentCommand("", "", "gpt-test", "low", 30))
		cmd.Env = []string{
			"PATH=" + dir + ":/usr/bin:/bin",
			"ADC_MCP_NAME=adc",
			"ADC_MCP_JSON={}",
			"ADC_SESSION_KEY=agent:main:case:plaintiff",
			"ADC_ASSIGNMENT=assignment",
			"ADC_TRAJECTORY_WORKSPACE=/adc-trajectory",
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
		want := "sessions export-trajectory --session-key agent:main:case:plaintiff --workspace /adc-trajectory --output attempt-1"
		if !strings.Contains(string(calls), want) {
			t.Fatalf("agent exit %d: calls missing %q:\n%s", agentExit, want, calls)
		}
	}
}

func TestOpenClawConfigCommandSearchModes(t *testing.T) {
	braveSet := `openclaw mcp set brave "$ADC_BRAVE_MCP_JSON"`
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

func TestPiRunArgs(t *testing.T) {
	opts := applyDefaults(Options{PiImage: "agentcourt-pi-sandbox"})
	for _, name := range []string{"", "adc-case-1-plaintiff"} {
		args := piRunArgs(opts, name, "/srv/out/pi-J1", []string{"OPENROUTER_API_KEY"}, []string{"--provider", "openrouter", "--model", "model-1"}, "instructions")
		got := "\x00" + strings.Join(args, "\x00") + "\x00"
		for _, want := range []string{
			"\x00run\x00--rm\x00",
			"\x00--network\x00host\x00",
			"\x00-e\x00OPENROUTER_API_KEY\x00",
			"\x00-v\x00/srv/out/pi-J1:/home/user\x00",
			"\x00agentcourt-pi-sandbox\x00--provider\x00openrouter\x00--model\x00model-1\x00-e\x00/opt/pi-extensions/pi-mcp-adapter/node_modules/pi-mcp-adapter\x00--mode\x00json\x00-p\x00instructions\x00",
		} {
			if !strings.Contains(got, want) {
				t.Fatalf("Pi args missing %q in %#v", want, args)
			}
		}
		if hasName := strings.Contains(got, "\x00--name\x00"+name+"\x00"); hasName != (name != "") {
			t.Fatalf("Pi args name %q: %#v", name, args)
		}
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
	if err := state.startPiLawyer(context.Background(), "plaintiff", "8001"); err != nil {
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
	server := readJSONMap(t, filepath.Join(settingsDir, "mcp-adapter.json"))["mcpServers"].(map[string]any)["adc"].(map[string]any)
	parsed, err := url.Parse(server["url"].(string))
	if err != nil {
		t.Fatalf("parse MCP URL: %v", err)
	}
	if parsed.Host != "127.0.0.1:8001" || parsed.Query().Get("case_id") != "case-1" || parsed.Query().Get("role_id") != "plaintiff" || server["directTools"] != true {
		t.Fatalf("server = %#v", server)
	}
	if len(state.secretFiles) != 2 {
		t.Fatalf("secret files = %#v", state.secretFiles)
	}
	log := readFakeRuntimeLog(t)
	for _, want := range []string{
		"run --rm --name adc-case-1-plaintiff --network host",
		"agentcourt-pi-sandbox --provider openai-codex --model " + DefaultLawyerModel + " --thinking " + DefaultLawyerThinking + " -e " + lawyersearch.PiExtension + " -e " + defaultPiMCPAdapter + " --mode json -p",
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
	if err := state.cleanupSecrets(); err != nil {
		t.Fatalf("cleanup secrets: %v", err)
	}
	for _, path := range state.secretFiles {
		if _, err := os.Stat(path); !os.IsNotExist(err) {
			t.Fatalf("secret file still exists %s: %v", path, err)
		}
	}
}

func TestStartPiLawyerWithBraveSearch(t *testing.T) {
	state := newPiLawyerTestState(t, lawyerAuthConfig{Mode: "api-key"})
	state.opts.LawyerSearch = lawyersearch.Brave
	if err := state.startPiLawyer(context.Background(), "plaintiff", "8001"); err != nil {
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
	if err := state.startPiLawyer(context.Background(), "defendant", "8001"); err != nil {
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

func TestStopProcessStopsNamedPodmanContainer(t *testing.T) {
	cmd := exec.Command("sleep", "60")
	if err := cmd.Start(); err != nil {
		t.Fatalf("start sleep: %v", err)
	}
	t.Cleanup(func() {
		if err := cmd.Process.Kill(); err != nil {
			t.Errorf("kill sleep: %v", err)
		}
		if err := cmd.Wait(); err == nil {
			t.Errorf("sleep exited without the kill signal")
		}
	})
	finished := make(chan struct{})
	close(finished)
	state := &runState{opts: Options{PodmanCommand: fakeContainerRuntime(t, 0, "")}}
	err := state.stopProcess(&processRecord{
		name:     "pi-lawyer-plaintiff",
		kind:     "podman",
		command:  cmd,
		stopName: "adc-case-1-plaintiff",
		finished: finished,
	})
	if err != nil {
		t.Fatalf("stopProcess: %v", err)
	}
	if got := readFakeRuntimeLog(t); got != "stop adc-case-1-plaintiff" {
		t.Fatalf("runtime log = %q", got)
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

func fakeContainerRuntime(t *testing.T, exitCode int, output string) string {
	t.Helper()
	dir := t.TempDir()
	logPath := filepath.Join(dir, "runtime.log")
	t.Setenv("FAKE_CONTAINER_RUNTIME_LOG", logPath)
	t.Setenv("FAKE_CONTAINER_RUNTIME_EXIT", strconv.Itoa(exitCode))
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

func readFakeRuntimeLog(t *testing.T) string {
	t.Helper()
	raw, err := os.ReadFile(os.Getenv("FAKE_CONTAINER_RUNTIME_LOG"))
	if err != nil {
		t.Fatalf("read fake runtime log: %v", err)
	}
	return strings.TrimSpace(string(raw))
}

func assertBuiltinMCPDisabled(t *testing.T, settings map[string]any) {
	t.Helper()
	extensions, ok := settings["extensions"].([]any)
	if !ok || len(extensions) != 1 || extensions[0] != "-builtin:mcp" {
		t.Fatalf("settings extensions = %#v", settings["extensions"])
	}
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

func TestJurorInstructionsStopAfterActiveOpportunity(t *testing.T) {
	t.Parallel()

	text, err := renderInstructions(DefaultJurorInstructionsPath(), instructionData{
		CaseID:           "case-1",
		PrincipalID:      "J2",
		OpportunityID:    "opp-1",
		OpportunityPhase: "deliberation",
		MCPServer:        "adc",
		MaxOutputTokens:  piJurorMaxOutputTokens,
	})
	if err != nil {
		t.Fatalf("renderInstructions: %v", err)
	}
	for _, want := range []string{
		"at most 16384 output tokens",
		"opportunity opp-1 in phase deliberation",
		"After `adc_submit_decision` returns `ok: true`, stop.",
		"Do not wait for another juror opportunity.",
		"ADC will start a new Pi process if juror J2 later receives another opportunity.",
		"the prompt includes the trial transcript from openings through closings",
	} {
		if !strings.Contains(text, want) {
			t.Fatalf("juror instructions missing %q:\n%s", want, text)
		}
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
