// Package lawyersearch selects the web search tools that local lawyer agents
// receive: OpenAI's hosted web_search tool, Brave's MCP server, or both.
package lawyersearch

import (
	"encoding/json"
	"fmt"
	"os"
	"strings"
)

const (
	OpenAI  = "openai"
	Brave   = "brave"
	Both    = "both"
	Default = OpenAI

	// APIKeyEnv names the host variable that carries the Brave Search API key
	// into lawyer containers.
	APIKeyEnv = "BRAVE_API_KEY"

	// PiExtension is the Pi extension in the Pi image that adds OpenAI's
	// hosted web_search tool to each model request.
	PiExtension = "/opt/pi-extensions/openai-web-search.ts"

	// BraveServer names the Brave MCP server in agent configuration.
	BraveServer = "brave"

	braveEntry        = "/opt/brave-search-mcp/node_modules/@brave/brave-search-mcp-server/dist/index.js"
	braveEnabledTools = "brave_web_search brave_news_search"
)

// Normalize returns the canonical form of mode, with Default for an empty
// value.
func Normalize(mode string) string {
	mode = strings.ToLower(strings.TrimSpace(mode))
	if mode == "" {
		return Default
	}
	return mode
}

// Validate checks a normalized mode and, when the mode uses Brave, that the
// Brave API key is set.
func Validate(mode string) error {
	switch mode {
	case OpenAI, Brave, Both:
	default:
		return fmt.Errorf("invalid lawyer search %q; expected openai, brave, or both", mode)
	}
	if UsesBrave(mode) && strings.TrimSpace(os.Getenv(APIKeyEnv)) == "" {
		return fmt.Errorf("%s is required for lawyer search %q", APIKeyEnv, mode)
	}
	return nil
}

// UsesOpenAI reports whether mode gives lawyers OpenAI's hosted web_search.
func UsesOpenAI(mode string) bool {
	return mode == OpenAI || mode == Both
}

// UsesBrave reports whether mode gives lawyers Brave's MCP server.
func UsesBrave(mode string) bool {
	return mode == Brave || mode == Both
}

// PiAdapterServer returns the pi-mcp-adapter entry for Brave's MCP server.
// The adapter passes the container environment, including the API key, to
// the server.
func PiAdapterServer() map[string]any {
	return map[string]any{
		"command":     "node",
		"args":        []string{braveEntry, "--transport", "stdio"},
		"env":         map[string]string{"BRAVE_MCP_ENABLED_TOOLS": braveEnabledTools},
		"lifecycle":   "keep-alive",
		"directTools": true,
		"toolPrefix":  "none",
	}
}

// OpenClawServerJSON returns the openclaw mcp set value for Brave's MCP
// server.  OpenClaw does not pass its environment to stdio servers, so the
// key is named for OpenClaw's ${VAR} substitution.
func OpenClawServerJSON() (string, error) {
	raw, err := json.Marshal(map[string]any{
		"command": "node",
		"args":    []string{braveEntry, "--transport", "stdio"},
		"env": map[string]string{
			APIKeyEnv:                 "${" + APIKeyEnv + "}",
			"BRAVE_MCP_ENABLED_TOOLS": braveEnabledTools,
		},
	})
	if err != nil {
		return "", fmt.Errorf("marshal Brave MCP server config: %w", err)
	}
	return string(raw), nil
}
