import type { ExtensionAPI } from "@earendil-works/pi-coding-agent";

// Adds OpenAI's hosted web_search tool to each Responses request.  Pi's Codex
// provider declares function tools in an additional_tools input item and
// sends no top-level tools field, so the hosted tool goes in a new one.
export default function (pi: ExtensionAPI) {
	pi.on("before_provider_request", (event) => {
		const payload = event.payload as { tools?: Array<{ type?: string }> };
		const tools = Array.isArray(payload.tools) ? payload.tools : [];
		if (tools.some((tool) => tool.type === "web_search")) {
			return undefined;
		}
		return { ...payload, tools: [...tools, { type: "web_search" }] };
	});
}
