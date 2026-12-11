package lawyersearch

import (
	"encoding/json"
	"strings"
	"testing"
)

func TestNormalize(t *testing.T) {
	for input, want := range map[string]string{"": OpenAI, " Brave ": Brave, "BOTH": Both, "openai": OpenAI} {
		if got := Normalize(input); got != want {
			t.Fatalf("Normalize(%q) = %q, want %q", input, got, want)
		}
	}
}

func TestValidate(t *testing.T) {
	t.Setenv(APIKeyEnv, "")
	if err := Validate(OpenAI); err != nil {
		t.Fatalf("Validate(openai) error = %v", err)
	}
	for _, mode := range []string{Brave, Both} {
		err := Validate(mode)
		if err == nil || !strings.Contains(err.Error(), APIKeyEnv) {
			t.Fatalf("Validate(%s) without key error = %v", mode, err)
		}
	}
	t.Setenv(APIKeyEnv, "key")
	for _, mode := range []string{Brave, Both} {
		if err := Validate(mode); err != nil {
			t.Fatalf("Validate(%s) error = %v", mode, err)
		}
	}
	if err := Validate("google"); err == nil {
		t.Fatal("Validate(google) succeeded")
	}
}

func TestModes(t *testing.T) {
	cases := []struct {
		mode   string
		openai bool
		brave  bool
	}{
		{OpenAI, true, false},
		{Brave, false, true},
		{Both, true, true},
	}
	for _, tc := range cases {
		if UsesOpenAI(tc.mode) != tc.openai || UsesBrave(tc.mode) != tc.brave {
			t.Fatalf("mode %s: UsesOpenAI = %v, UsesBrave = %v", tc.mode, UsesOpenAI(tc.mode), UsesBrave(tc.mode))
		}
	}
}

func TestOpenClawServerJSONNamesKeyForSubstitution(t *testing.T) {
	raw, err := OpenClawServerJSON()
	if err != nil {
		t.Fatal(err)
	}
	var server struct {
		Command string            `json:"command"`
		Args    []string          `json:"args"`
		Env     map[string]string `json:"env"`
	}
	if err := json.Unmarshal([]byte(raw), &server); err != nil {
		t.Fatal(err)
	}
	if server.Command != "node" || len(server.Args) != 3 || server.Args[0] != braveEntry {
		t.Fatalf("server = %+v", server)
	}
	if server.Env[APIKeyEnv] != "${BRAVE_API_KEY}" {
		t.Fatalf("env key = %q", server.Env[APIKeyEnv])
	}
	if server.Env["BRAVE_MCP_ENABLED_TOOLS"] != braveEnabledTools {
		t.Fatalf("enabled tools = %q", server.Env["BRAVE_MCP_ENABLED_TOOLS"])
	}
}
