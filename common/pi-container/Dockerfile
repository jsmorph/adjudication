FROM debian:trixie-slim

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl git nodejs npm openssl sudo && \
    rm -rf /var/lib/apt/lists/*

ARG PI_CODING_AGENT_PACKAGE=@earendil-works/pi-coding-agent@1.8.0
ARG PI_MCP_ADAPTER_PACKAGE=pi-mcp-adapter@7.0.1
ARG BRAVE_SEARCH_MCP_PACKAGE=@brave/brave-search-mcp-server@2.2.0
RUN npm install -g node@22.19.0 && \
    node --version && \
    npm install -g "${PI_CODING_AGENT_PACKAGE}" && \
    npm install --prefix /opt/pi-extensions/pi-mcp-adapter "${PI_MCP_ADAPTER_PACKAGE}" --legacy-peer-deps && \
    npm install --prefix /opt/brave-search-mcp "${BRAVE_SEARCH_MCP_PACKAGE}" && \
    npm cache clean --force

COPY extensions/openai-web-search.ts /opt/pi-extensions/openai-web-search.ts
RUN chmod -R a+rX /opt/pi-extensions /opt/brave-search-mcp

RUN useradd -m user && echo 'user ALL=(ALL) NOPASSWD:ALL' > /etc/sudoers.d/user
USER user
WORKDIR /home/user/work
ENTRYPOINT ["pi"]
