# ADC Capabilities

| Capability | Implementation and reference |
| --- | --- |
| Procedural validation | The Lean engine checks actions, phases, role authority, and selected limits.  [Procedure Execution](logic.md) describes the request loop, and the [implementation matrix](ARCP-matrix.md) records rule coverage. |
| Replay verification | `adc verify-certificate` checks accepted transitions against the packet's final state.  The [manual](../manual.md#adc-verify-certificate) describes the files and checks. |
| Attested execution | The [Docker runbook](../Dockerfile.md) describes EC2 NitroTPM execution and artifact verification. |
| External agents | Pi or OpenClaw lawyers and Pi jurors act through the case-owned Role API and MCP adapter.  Judge and clerk roles use direct model calls.  [Agents](agents.md) describes their placement and lifecycle. |
| Jury selection | A request-spec pool supplies candidates for questionnaires, voir dire, challenges, and empanelment.  See [Juries](juries.md). |
| Protective orders | Judge actions record and lift orders.  Access enforcement based on those orders remains unimplemented.  See [Protective Orders](protectiveorders.md). |
| Court profiles | Built-in profiles select jurisdiction policy, and local-rule overrides adjust supported limits.  See [Courts](courts.md) and [Local Rules Limits](limits.md). |
| Scenario execution | JSON scenarios supply initial state, role definitions, deterministic turns or an opportunity loop, and assertions.  The [manual](../manual.md#scenario-files) describes input and validation. |
| Record access | `adc pacer` lists and fetches docket entries and filings from SQLite.  Service APIs expose run artifacts and submitted evidence.  See [AACER](aacer.md). |
| Judge evaluation | Fixture-based suites score decisions and compare prompts through the runtime and Lean validator.  See [Judge Evaluations](../../evals/adc/judge/README.md). |
