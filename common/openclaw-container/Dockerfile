ARG OPENCLAW_BASE_IMAGE=ghcr.io/openclaw/openclaw:2026.12.6@sha256:6c0395d7c81417b33d9206ae9a8cfc1554923ba1018da15a4e0dc31fb8d1389a

FROM debian:trixie-slim AS brave

ARG BRAVE_SEARCH_MCP_PACKAGE=@brave/brave-search-mcp-server@2.2.0

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates nodejs npm && \
    rm -rf /var/lib/apt/lists/*

RUN npm install --prefix /opt/brave-search-mcp "${BRAVE_SEARCH_MCP_PACKAGE}" && \
    chmod -R a+rX /opt/brave-search-mcp

FROM ${OPENCLAW_BASE_IMAGE}

COPY --from=brave /opt/brave-search-mcp /opt/brave-search-mcp
