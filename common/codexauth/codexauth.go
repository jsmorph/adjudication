// Package codexauth reads the ChatGPT credential in a Codex auth.json file
// and converts it to the credential that Pi's openai-codex provider reads.
package codexauth

import (
	"encoding/base64"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"
)

// MinimumLifetime is the shortest remaining access-token lifetime a run
// accepts.  Pi receives no refresh token, so the access token must outlast
// the run.
const MinimumLifetime = 24 * time.Hour

// DefaultPath returns $CODEX_HOME/auth.json when CODEX_HOME is set and
// ~/.codex/auth.json otherwise.
func DefaultPath() string {
	if codexHome := strings.TrimSpace(os.Getenv("CODEX_HOME")); codexHome != "" {
		return filepath.Join(codexHome, "auth.json")
	}
	home, err := os.UserHomeDir()
	if err != nil || strings.TrimSpace(home) == "" {
		return filepath.Join(".codex", "auth.json")
	}
	return filepath.Join(home, ".codex", "auth.json")
}

// Credential is the ChatGPT access token from a Codex auth.json file.
type Credential struct {
	AccessToken string
	AccountID   string
	Expires     time.Time
}

// Load reads the ChatGPT access token in the Codex auth.json file at path,
// with the expiry and account id carried in the token.
func Load(path string) (Credential, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return Credential{}, fmt.Errorf("read Codex auth file %s: %w", path, err)
	}
	var file struct {
		Tokens *struct {
			AccessToken string `json:"access_token"`
		} `json:"tokens"`
	}
	if err := json.Unmarshal(raw, &file); err != nil {
		return Credential{}, fmt.Errorf("decode Codex auth file %s: %w", path, err)
	}
	if file.Tokens == nil || strings.TrimSpace(file.Tokens.AccessToken) == "" {
		return Credential{}, fmt.Errorf("Codex auth file %s has no ChatGPT access token", path)
	}
	token := strings.TrimSpace(file.Tokens.AccessToken)
	claims, err := decodeClaims(token)
	if err != nil {
		return Credential{}, fmt.Errorf("Codex auth file %s: %w", path, err)
	}
	return Credential{
		AccessToken: token,
		AccountID:   claims.accountID,
		Expires:     claims.expires,
	}, nil
}

// CheckLifetime returns an error when the access token expires less than
// minimum after now.
func (c Credential) CheckLifetime(now time.Time, minimum time.Duration) error {
	if remaining := c.Expires.Sub(now); remaining < minimum {
		return fmt.Errorf("Codex access token expires at %s, less than %s from now; renew it with codex login", c.Expires.UTC().Format(time.RFC3339), minimum)
	}
	return nil
}

// PiAuthJSON returns a Pi auth.json document holding one openai-codex OAuth
// entry.  The refresh token is empty, so Pi cannot refresh the credential and
// cannot rotate the refresh token of the operator's Codex login.
func (c Credential) PiAuthJSON() ([]byte, error) {
	raw, err := json.MarshalIndent(map[string]any{
		"openai-codex": map[string]any{
			"type":      "oauth",
			"access":    c.AccessToken,
			"refresh":   "",
			"expires":   c.Expires.UnixMilli(),
			"accountId": c.AccountID,
		},
	}, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("marshal Pi auth file: %w", err)
	}
	return append(raw, '\n'), nil
}

type tokenClaims struct {
	accountID string
	expires   time.Time
}

func decodeClaims(token string) (tokenClaims, error) {
	parts := strings.Split(token, ".")
	if len(parts) != 3 {
		return tokenClaims{}, fmt.Errorf("access token is not a JWT")
	}
	payload, err := base64.RawURLEncoding.DecodeString(parts[1])
	if err != nil {
		return tokenClaims{}, fmt.Errorf("decode access token payload: %w", err)
	}
	var claims struct {
		Exp  *json.Number `json:"exp"`
		Auth struct {
			ChatGPTAccountID string `json:"chatgpt_account_id"`
		} `json:"https://api.openai.com/auth"`
	}
	if err := json.Unmarshal(payload, &claims); err != nil {
		return tokenClaims{}, fmt.Errorf("decode access token claims: %w", err)
	}
	if claims.Exp == nil {
		return tokenClaims{}, fmt.Errorf("access token has no exp claim")
	}
	exp, err := claims.Exp.Int64()
	if err != nil {
		return tokenClaims{}, fmt.Errorf("access token exp claim %q: %w", claims.Exp.String(), err)
	}
	accountID := strings.TrimSpace(claims.Auth.ChatGPTAccountID)
	if accountID == "" {
		return tokenClaims{}, fmt.Errorf("access token has no chatgpt_account_id claim")
	}
	return tokenClaims{accountID: accountID, expires: time.Unix(exp, 0)}, nil
}
