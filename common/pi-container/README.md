# Pi Container Image

`common/pi-container/` builds the local Podman image used for Pi lawyer, juror, and council agents in live runs.  The active `adc run`, `aar run`, and `aard run` commands start Pi containers directly with Podman, mount one per-agent home directory, write Pi configuration into that home, and give the agent instructions for the current case role.  The image includes the pinned Pi MCP adapter at `/opt/pi-extensions/pi-mcp-adapter/node_modules/pi-mcp-adapter`, so normal runs do not install the adapter from npm at agent startup.  The default image name is `agentcourt-pi-sandbox`, and each runtime can override it with `--pi-image` or `PI_CONTAINER_IMAGE`.

## Files

| Path | Purpose |
| --- | --- |
| `Dockerfile` | Builds a local image with upstream Pi 1.8.0, the pinned Pi MCP adapter `pi-mcp-adapter@7.0.1`, Brave's MCP server `@brave/brave-search-mcp-server@2.2.0` under `/opt/brave-search-mcp`, the search extension, and runtime dependencies. |
| `extensions/openai-web-search.ts` | Pi extension, installed as `/opt/pi-extensions/openai-web-search.ts`, that adds OpenAI's hosted `web_search` tool to each model request. |
| `build-image.sh` | Runs `podman build` for the local image. |

Live runs in `adc/`, `arb/`, and `arbd/` start containers from the local-run code path in each runtime, so this directory supplies the image and nothing else.

## Build

Run this command from `common/pi-container/`:

```bash
./build-image.sh
```

Run this command from the repository root if you prefer an explicit path:

```bash
common/pi-container/build-image.sh
```

`PI_CONTAINER_IMAGE` overrides the tag:

```bash
PI_CONTAINER_IMAGE=my-pi-agent common/pi-container/build-image.sh
```

## Runtime Use

The three live-agent commands use the image for Pi lawyers and for Pi jurors or council members:

| Runtime | Agent role | Default adapter |
| --- | --- | --- |
| `adc run` | Lawyers and jurors | `/opt/pi-extensions/pi-mcp-adapter/node_modules/pi-mcp-adapter` |
| `aar run` | Lawyers and council members | `/opt/pi-extensions/pi-mcp-adapter/node_modules/pi-mcp-adapter` |
| `aard run` | Lawyers and council members | `/opt/pi-extensions/pi-mcp-adapter/node_modules/pi-mcp-adapter` |

Each process gets a private `/home/user` mount under the run output directory.  The runtime writes Pi settings, MCP server configuration in `.pi/agent/mcp-adapter.json`, model request settings, and role instructions into that directory before starting the container.  Pi settings disable Pi's built-in MCP extension, which the adapter replaces.  Lawyers see the case tools as direct tools, while jurors and council members call them through the adapter's `mcp` proxy tool.  Agent access to the case goes through MCP and the case HTTP API, with the private home mount carrying the Pi configuration and agent-local files.  The adapter path lives outside `/home/user` because the runtime mounts a fresh home for each agent.

`--lawyer-search` chooses the web search tools of Pi lawyers.  With `openai`, the default, or `both`, the runtime loads the search extension, which adds `{"type":"web_search"}` to the request through Pi's `before_provider_request` hook.  Pi 1.8.0 has no setting for OpenAI's hosted tools.  Its `openai-codex` provider declares function tools in an `additional_tools` input item and sends no top-level `tools` field, so the extension adds that field.  Pi drops the `web_search_call` items in the response and keeps the answer text and its citations.  With `brave` or `both`, `mcp-adapter.json` adds a `brave` stdio server that runs Brave's MCP server with only `brave_web_search` and `brave_news_search` enabled, and the container receives `BRAVE_API_KEY`.  The adapter passes the container environment to the server.  The model can read `BRAVE_API_KEY` through `bash`.  The image contains no browser.

Pi jurors and council members require the provider credentials named by the selected pool entries.  The current local pools use OpenRouter, so live runs require `OPENROUTER_API_KEY`.  Pool records supply the model request configuration, including provider, model, quantization, request parameters, and persona.  Pi lawyers use the `openai-codex` provider with a credential taken from the operator's Codex `auth.json`, or the `openai` provider with `OPENAI_API_KEY`.
