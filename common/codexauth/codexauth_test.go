package codexauth

import (
	"encoding/base64"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func testToken(t *testing.T, claims map[string]any) string {
	t.Helper()
	payload, err := json.Marshal(claims)
	if err != nil {
		t.Fatal(err)
	}
	return "eyJhbGciOiJSUzI1NiJ9." + base64.RawURLEncoding.EncodeToString(payload) + ".c2ln"
}

func writeAuthFile(t *testing.T, value any) string {
	t.Helper()
	raw, err := json.Marshal(value)
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(t.TempDir(), "auth.json")
	if err := os.WriteFile(path, raw, 0o600); err != nil {
		t.Fatal(err)
	}
	return path
}

func TestLoadAndPiAuthJSON(t *testing.T) {
	expires := time.Date(2026, 12, 18, 18, 7, 41, 0, time.UTC)
	token := testToken(t, map[string]any{
		"exp": expires.Unix(),
		"https://api.openai.com/auth": map[string]any{
			"chatgpt_account_id": "account-1",
		},
	})
	path := writeAuthFile(t, map[string]any{
		"auth_mode": "chatgpt",
		"tokens": map[string]any{
			"access_token":  token,
			"refresh_token": "refresh-secret",
		},
	})
	cred, err := Load(path)
	if err != nil {
		t.Fatal(err)
	}
	if cred.AccessToken != token || cred.AccountID != "account-1" || !cred.Expires.Equal(expires) {
		t.Fatalf("credential = %+v", cred)
	}
	raw, err := cred.PiAuthJSON()
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(raw), "refresh-secret") {
		t.Fatalf("Pi auth file contains the Codex refresh token: %s", raw)
	}
	var decoded map[string]map[string]any
	if err := json.Unmarshal(raw, &decoded); err != nil {
		t.Fatal(err)
	}
	entry := decoded["openai-codex"]
	if entry["type"] != "oauth" || entry["access"] != token || entry["refresh"] != "" || entry["accountId"] != "account-1" {
		t.Fatalf("Pi entry = %v", entry)
	}
	if got := int64(entry["expires"].(float64)); got != expires.UnixMilli() {
		t.Fatalf("expires = %d, want %d", got, expires.UnixMilli())
	}
}

func TestLoadRejectsMissingToken(t *testing.T) {
	path := writeAuthFile(t, map[string]any{"OPENAI_API_KEY": "sk-test"})
	if _, err := Load(path); err == nil || !strings.Contains(err.Error(), "no ChatGPT access token") {
		t.Fatalf("Load error = %v", err)
	}
}

func TestLoadRejectsMissingAccountID(t *testing.T) {
	path := writeAuthFile(t, map[string]any{
		"tokens": map[string]any{"access_token": testToken(t, map[string]any{"exp": 1})},
	})
	if _, err := Load(path); err == nil || !strings.Contains(err.Error(), "chatgpt_account_id") {
		t.Fatalf("Load error = %v", err)
	}
}

func TestCheckLifetime(t *testing.T) {
	now := time.Date(2026, 12, 9, 12, 0, 0, 0, time.UTC)
	cred := Credential{Expires: now.Add(30 * time.Hour)}
	if err := cred.CheckLifetime(now, MinimumLifetime); err != nil {
		t.Fatal(err)
	}
	cred.Expires = now.Add(23 * time.Hour)
	if err := cred.CheckLifetime(now, MinimumLifetime); err == nil || !strings.Contains(err.Error(), "codex login") {
		t.Fatalf("CheckLifetime error = %v", err)
	}
}
