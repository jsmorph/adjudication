# Lawyer Codex Auth

## Purpose

Local lawyer containers, Pi or OpenClaw, can authenticate with either a Codex `auth.json` file or `OPENAI_API_KEY`.  The preferred local path is Codex auth, because it lets `aar run` use the same ChatGPT/Codex subscription credentials used by Codex.  Pi council agents use their own provider configuration from the selected council pool, usually OpenRouter through `OPENROUTER_API_KEY`.

## Codex Auth Mode

`aar run` reads the selected `auth.json` and decodes the access token's expiry and ChatGPT account id before it starts any agent.  Each lawyer then receives the credential in the form its agent reads.

A Pi lawyer receives `.pi/agent/auth.json` in its home directory, `pi-lawyer-ROLE/` under the run output directory.  The file holds an `openai-codex` entry with the access token, its expiry, and the account id, and an empty refresh token.  Pi refreshes an OAuth credential once it expires, and a refresh can issue a new refresh token and invalidate the old one, which would log out the operator's Codex CLI and the other lawyer.  Without a refresh token the Pi lawyer cannot refresh, so `aar run` refuses to start a local Pi lawyer when the access token expires in less than 24 hours.  `codex login` issues a new token.

For an OpenClaw lawyer, `aar run` copies the selected `auth.json` file into a private per-lawyer Codex home under the run output directory.  It mounts that directory into the OpenClaw container, sets `CODEX_HOME` to the mount point, unsets `OPENAI_API_KEY`, extracts the staged access token, and imports that token into OpenClaw with `openclaw models auth paste-token --provider openai --profile-id openai:codex`.

`aar run` does not mount the operator's whole Codex home.  The container needs `auth.json`, not local logs, history, configuration, or unrelated state.  Each OpenClaw lawyer container receives its own staged copy so token or session writes cannot race with another lawyer container.

Use Codex auth explicitly:

```bash
.bin/aar run \
  --lawyer-auth codex \
  --codex-auth "$HOME/.codex/auth.json" \
  ex01
```

Use automatic selection, the default, when either auth path is acceptable:

```bash
.bin/aar run --lawyer-auth auto ex01
```

`auto` first looks for a Codex auth file with a ChatGPT access token.  If none is available, it uses `OPENAI_API_KEY`.  `api-key` mode requires `OPENAI_API_KEY`, creates no staged credentials, and runs Pi lawyers with Pi's `openai` provider.

## Secret Handling

`auth.json` contains bearer credentials and refresh material.  Treat the source file, every staged copy, and every Pi lawyer `auth.json` as secrets.  Do not write the file contents to logs, event records, work notes, transcripts, run summaries, or support tickets.

`aar run` removes staged Codex homes and Pi lawyer credential files when the run finishes.  An interrupted process can leave these files in the output directory, so review run directories for `auth.json` and `mcp-adapter.json` before preserving or sharing artifacts.  With `--lawyer-search brave` or `both`, each lawyer container receives `BRAVE_API_KEY` in its environment, and the model can read it through its shell, as it can read `OPENAI_API_KEY` in API-key mode.
