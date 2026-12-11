# AAR Process And HTTP Specification

## Scope

This specification defines the external behavior used to test AAR.  Tests start AAR processes, observe their exit status and standard streams, and call HTTP endpoints.  Tests do not call Lean directly, import Go packages, inspect in-memory state, or rely on agent behavior.

This specification covers `aar case`, the direct case service under `/api/v1`, the Clerk service under `/clerk/v1`, the Lawyer API, and the Council API.  `aar run` is covered here only through Clerk-created runs.

## Process Model

`aar case` runs one case from start to terminal state.  It accepts command-line flags that identify the complaint, case id, run id, output directory, private case API address, and council backend.  During startup it starts one private case API listener that serves health, lawyer, and council role paths.

When the private case API starts, `aar case` writes a diagnostic line with this exact prefix: `caseapi listening on `.  The suffix is the private base URL, without a role path.  Direct process tests may use that line to call the child role APIs.  `aar service` does not use stderr for URL discovery.

`aar case` writes a JSON summary line to standard output when the case reaches a terminal state.  A normal arbitration result uses `status: "ok"`.  A procedural case failure, such as a lawyer missed deadline or exhausted attempt budget, uses `status: "failed"` and still exits `0`.

A nonzero `aar case` exit status reports process or runtime failure.  Examples include invalid command-line input, unreadable complaint files, failure to start a required HTTP listener, engine execution failure, storage failure, or invalid internal state.  Participant failure should not produce a nonzero process exit.

`aar service` runs until interrupted or until its parent process stops it.  It writes `aar service listening on http://{addr}` to standard error after successful startup.  It requires an output root and the path to the `aar` binary used for child cases or runs.  The direct `/api/v1` routes also use a registry directory.

The direct service starts one `aar case` child for each created `/api/v1` case.  The service assigns the child's private case API address before startup, records the child process id, private case API base URL, stdout and stderr log paths, child exit code, parsed stdout summary, and service-level status.  After starting the child, the service polls `GET /health` on the assigned private case API base.  A successful health response marks the case `running`; startup timeout marks it `failed`.

The Clerk service starts one full local `aar run` child for each ordinary `/clerk/v1` case.  A local Clerk-started run starts the case process, MCP server, local Pi or OpenClaw lawyers when configured, and Pi council agents when deliberation begins.  The service records run status in `clerk.json` under the run output directory, including attested execution metadata when the request uses attested mode.

## Common HTTP Rules

All service and role API responses are JSON unless the endpoint serves an artifact file.  JSON responses use an `ok` field.  HTTP status describes request handling, while `ok` describes the AAR operation in the body.

All error responses include an `error` object.  That object has a machine-readable `code` and a human-readable `message`.  Request-level errors use ordinary HTTP status codes such as `400`, `401`, `404`, `405`, `410`, `413`, or `502`.

Procedural tool rejection usually returns HTTP `200` with `ok: false`.  The server understood the request and rejected the attempted role action.  These errors include stale opportunity ids, wrong active role, missing opportunity id, invalid tool arguments, exhausted attempts, and turn timeout.

If `aar service` starts with a bearer token, every HTTP request to the service must include `Authorization: Bearer {token}`.  Missing or wrong tokens return HTTP `401` with `ok: false`.  Private role APIs started by `aar case` do not enforce the service bearer token.

## Service APIs

`aar service` has two case-management API groups.  The direct case API under `/api/v1/cases` starts `aar case` children and can proxy role API calls by `case_id`.  The Clerk API under `/clerk/v1/cases` starts full `aar run` children and exposes run inspection endpoints.

### Direct Case API

`POST /api/v1/cases` starts a new case.  The JSON request includes `complaint_path` and may include `case_id`, `run_id`, `case_files`, `policy_path`, `out_dir`, `council_backend`, timeouts, attempt limits, response limits, common root, engine path, council pool path, prompt paths, and attorney instruction paths.  On success, the service returns HTTP `202` with `ok: true` and a `case` record.

The returned case record contains `case_id`, `run_id`, `status`, `complaint_path`, `out_dir`, `caseapi_base`, `council_backend`, timestamps, and service log paths.  While the child starts, `status` is `starting`.  After the child case API answers `GET /health`, the service marks the case `running`.

`GET /api/v1/cases` lists known cases.  It accepts an optional `status` query parameter.  The response body has `ok: true` and a `cases` array sorted by creation time.

`GET /api/v1/cases/{case_id}` returns one public case record.  Unknown case ids return HTTP `404` with `code: "unknown_case"`.  The returned record reflects the latest registry state known to the service.

`GET /api/v1/cases/{case_id}/result` returns the current or final result.  For an active case with a live Lawyer API, the service proxies to the child observer result endpoint.  For a completed child, the service reads `run.json` from the case output directory and returns the final result shape.

If a child has no final artifact yet, the result endpoint returns `ok: true`, the service status, and a message that the case is pending or has no final result.  If the child exited `0` with `status: "failed"` in its stdout summary, the service result endpoint returns `status: "failed"` and the failure message.  If `run.json` exists, the response also includes the structured `failure` object.

`POST /api/v1/cases/{case_id}/cancel` cancels an active case.  The service marks the record `canceling`, signals the child, kills it if needed, and later records `canceled` after the child exits.  The endpoint returns `ok: true` with the current public case record.

`GET /api/v1/cases/{case_id}/artifacts` lists the primary artifact names exposed by the service.  `GET /api/v1/cases/{case_id}/artifacts/{name}` serves an exact listed artifact name within the output directory.  An unlisted name returns `unknown_artifact`.  Artifact path errors return JSON; successful file reads use normal file serving.

`GET /api/v1/cases/{case_id}/evidence/{evidence_id}` serves accepted evidence by evidence id from `evidence-manifest.json` and `evidence-store/`.  Local case processes write the manifest at evidence-registry initialization and after each accepted submitted-evidence item, so active cases can serve evidence after the corresponding manifest update.  Unknown cases, pending manifests, missing terminal manifests, bad manifests, missing paths, and unknown evidence ids return JSON errors.

### Clerk API

`POST /clerk/v1/cases` starts a full local `aar run` child unless the request asks for another execution mode.  The ordinary JSON request mirrors `aar run` options in structured form.  Common fields include `example`, `complaint_path`, `case_files`, `out_dir`, `policy_path`, `council_size`, `evidence_standard`, `council_pool_path`, `lawyer_auth`, `lawyer_search`, `codex_auth_path`, `auto_lawyers`, `plaintiff_lawyer_agent`, `defendant_lawyer_agent`, `lawyer_model`, `lawyer_thinking`, `mcp_public_base_url`, `pi_image`, `pi_mcp_adapter`, and council output limits.

The request may include `execution`.  If `execution` is omitted, the service uses local execution for compatibility with existing clients.  If `execution` is present, `execution.mode` is required and must be `local` or `attested`; local execution rejects nested attestation config.

Attested Clerk execution accepts the same case selectors as local Clerk execution: either `example`, or `complaint_path` with optional `case_files`.  For complaint input, the attested driver calls the Go `aar case-packet` command on the service host, uploads `case.tar.gz` and `case-packet.json` under the S3 input prefix through `dev`, and sends packet hashes to the exec AMI.  Attested mode still rejects unsupported ordinary run overrides such as policy paths, council pools, agent settings, and timeout overrides.  The attestation config must provide, either in the request or through service defaults, the attested driver path, input S3 prefix, exec AMI, expected PCR4, and expected PCR7.

Attested Clerk execution requires verification.  The service rejects `verify: false`, passes `--verify` to the attested driver, and records `completed` only if the driver exits successfully, writes `verification.log`, extracts `aar-output/`, and leaves a readable `aar-output/run.json`.  A failed remote run or a verification failure produces a failed Clerk record even when downloaded artifacts remain available for inspection.

`GET /clerk/v1/cases` lists Clerk cases.  `GET /clerk/v1/cases/{case_id}` returns one Clerk record, including the execution object for attested cases.  `GET /clerk/v1/cases/{case_id}/result` returns the final or pending run result, reading `run.json` from `aar-output/` for verified attested cases.  `POST /clerk/v1/cases/{case_id}/kill` stops an attached active child process and records the resulting service status.

`GET /clerk/v1/cases/{case_id}/artifacts` lists primary run artifacts.  For attested records, the list also includes downloaded top-level attestation files when present, including `run.env`, `progress.log`, `launcher.log`, `run.log`, `manifest.json`, `manifest.sha384`, `attestation.b64`, `attestation.txt`, `verification.log`, `case.tar.gz`, `case-packet.json`, `aar-output.tar.gz`, and `aar-partial.tar.gz`.  `GET /clerk/v1/cases/{case_id}/artifacts/{name}` serves one exact listed artifact name.  `GET /clerk/v1/cases/{case_id}/evidence/{evidence_id}` serves accepted submitted evidence by evidence id from the local output directory or the extracted attested output packet; active local records without a manifest return HTTP `409` with error code `evidence_manifest_pending`.

The service role proxy routes are for direct `/api/v1/cases` records.  A Clerk-started run has its own case process and MCP server inside the child `aar run` process.

## Lawyer HTTP API

The Lawyer API is available at `/lawyerapi/v1` on either the private `aar case` listener or the public service proxy.  The lawyer roles are `plaintiff` and `defendant`.  The `observer` role is read-only.

`GET /lawyerapi/v1/get?case_id={case_id}&role_id={role_id}` returns role status, prompt, tools, limits, and turn state.  `GET /lawyerapi/v1/wait?case_id={case_id}&role_id={role_id}` waits for a state change or timeout and returns the same response shape plus a `wait` object.  `GET /lawyerapi/v1/status?case_id={case_id}&role_id={role_id}` returns compact case status.  `GET /lawyerapi/v1/result?case_id={case_id}&role_id={role_id}` returns the final result or pending status.

`POST /lawyerapi/v1/do` executes one tool call.  The JSON body must include `case_id`, `role_id`, `tool`, and `arguments`.  Mutating lawyer calls must also include the active `opportunity_id`; the value must match `turn.opportunity_id` from the current ready response.

A ready lawyer turn returns `status: "ready"`, a non-empty `prompt`, a non-null `turn`, `limits`, and the tools available to that role.  A waiting lawyer returns `status: "waiting"` and no mutating tools.  A terminal successful case returns `status: "done"`, and a terminal failed case returns `status: "failed"`.

The active `turn` object contains the current role, phase, opportunity id, turn number, deadline, live remaining milliseconds, maximum attempts, remaining attempts, and completion flag.  Every ready-turn response must include the current attempt count and deadline state.  Tests should treat `turn.opportunity_id` as the only valid id for mutating calls.

Invalid mutating lawyer calls that count against the attempt budget reduce `attempts_remaining`.  Before exhaustion, the response has HTTP `200`, `ok: false`, an error object, and updated turn state.  When attempts reach zero, AAR records a procedural opportunity failure and the case becomes `status: "failed"`.

If a lawyer turn deadline expires, AAR records a procedural opportunity failure.  The case becomes `status: "failed"`, and `aar case` exits `0` after writing a stdout summary with `status: "failed"`.  Direct `aar case` clients should read terminal failure from stdout and `run.json` after process exit.  Service-managed cases also expose the same failure through completed lawyer, observer, and result reads because `aar service` remains running and reads the terminal artifacts.

The observer can call read-only tools through `POST /do`, including `case_status`.  The observer must not mutate case state.  The observer result endpoint is the service's source for active-case result reads.

## Council HTTP API

The Council API is available only when a case starts with `council_backend: "councilapi"` or `--council-backend councilapi`.  The API is available at `/councilapi/v1` on either the private `aar case` listener or the public service proxy.  Calls require `case_id` and `member_id`.

`GET /councilapi/v1/get?case_id={case_id}&member_id={member_id}` returns council-member status, prompt, tools, limits, and turn state.  `GET /councilapi/v1/wait?case_id={case_id}&member_id={member_id}` waits for a state change or timeout and returns the same response shape plus a `wait` object.  `POST /councilapi/v1/do` executes one council-member tool call.  `POST /councilapi/v1/fail` records that the assigned council agent process exited before completing the active council opportunity.

`POST /councilapi/v1/do` must include `case_id`, `member_id`, `opportunity_id`, `tool`, and `arguments`.  The `opportunity_id` must match the active council opportunity for that member.  The server supplies the trusted member id to vote submission; a caller-provided member id inside `arguments` has no authority.

A ready council turn returns `status: "ready"`, a non-empty `prompt`, a non-null `turn`, `limits`, and tools.  A waiting member returns `status: "waiting"` and no tools.  A member who failed an opportunity returns `status: "failed"`, no tools, and a structured failure object.

The active council `turn` object contains `role_id: "council"`, member id, phase, opportunity id, turn number, deliberation round, deadline, live remaining milliseconds, maximum attempts, remaining attempts, and completion flag.  Tests should use the returned `turn.opportunity_id` for mutating calls.  Tests should not infer the active member from roster order alone.

Invalid mutating council calls that count against the attempt budget reduce `attempts_remaining`.  Before exhaustion, the response has HTTP `200`, `ok: false`, an error object, and updated turn state.  When attempts reach zero, AAR records a procedural opportunity failure for that member.

Council-member failure does not by itself fail the case.  AAR marks that member `status: "failed"` with failure reason, opportunity id, and message.  The case continues if the council rules allow another member or round to proceed; if the rules produce a terminal result, the final result reflects those rules.

If a council member misses a deadline, AAR records the same kind of member failure.  The failed member's API reports `status: "failed"` and no tools.  Other members can still wait and act if the case remains active.

If the process supervising a council agent sees that the agent exited while AAR still reports the same member and opportunity as ready, it should call `POST /councilapi/v1/fail` with `case_id`, `member_id`, `opportunity_id`, and a factual `message`.  The request may include `reason: "agent_exited"`; that value is also the default when `reason` is omitted.  If the supervisor terminates a council agent because stdout plus stderr exceeded the configured byte limit, it should call the same endpoint with `reason: "agent_output_limit_exceeded"` and details containing `output_bytes` and `output_limit_bytes`.  AAR records the member failure, marks the member failed, and advances the case under the council rules.  If the opportunity already completed before the process exit was observed, the supervisor should not report a member failure.

## Terminal Results

A successful terminal case result has `status: "done"` in role result responses and `status: "ok"` in the `aar case` stdout summary.  The stdout summary includes the resolution, vote counts, run id, and output directory.  The output directory contains `run.json` with the final phase, case status, council votes, vote tally, final reason, final state, and generated artifacts.

A procedural lawyer failure has `status: "failed"` in role responses, service result responses, and the `aar case` stdout summary.  The summary includes an `error` string and a structured `failure` object.  The final state contains `case.status: "failed"`.

A council-member failure appears inside case state and events.  If the case later closes with a normal arbitration result, role result responses and the `aar case` stdout summary report the final arbitration result, while final state and events preserve the failed member.  If existing council rules produce a terminal non-merits result, the final result reports that rule-governed outcome rather than a process error.

## Failure Object

The structured failure object for participant failure has type `opportunity_failed`.  It identifies the role, phase, opportunity id, reason, and message.  Council-member failure also identifies the member id and may include model or invalid-reason details.

Lawyer failure reasons include `deadline_expired` and `attempts_exhausted`.  Council-member failure reasons include `deadline_expired`, `attempts_exhausted`, `request_failed`, `agent_exited`, and `agent_output_limit_exceeded`.  The `message` field should name the role or member, opportunity, and reason in plain text.

The same failure fact should appear in every applicable external report.  For a direct lawyer failure, `aar case` stdout and `run.json` should agree.  For a service-managed lawyer failure, service result, completed lawyer role status, observer status, and lawyer result should agree with the child stdout summary and `run.json`.  For a council-member failure, the failed member API, observer status, final state, and event log should agree.

## Test Obligations

Tests for this specification should start real `aar` processes and communicate over HTTP.  A direct `aar case` test should read standard error until it finds the private case API base URL line, then append the role API path for role calls.  A direct service test should start `aar service`, call `POST /api/v1/cases`, and use the service's public endpoints.  A Clerk service test should call `POST /clerk/v1/cases` and inspect the Clerk record, result, artifacts, and submitted evidence endpoints.

Tests should use short deadlines and small attempt budgets.  Attempt-exhaustion tests should prefer invalid tool calls over sleeps because they produce faster and more deterministic failures.  Deadline tests should use bounded waits and assert the terminal status after the deadline has actually expired.

Tests should assert exact external facts.  For a direct lawyer failure, assert process exit `0`, stdout summary `status: "failed"`, `run.json`, events, and a matching structured failure object.  For a service-managed lawyer failure, also assert service result `status: "failed"` and completed role responses `status: "failed"`.  For a council-member failure, assert failed member status, continued or rule-governed case progression, event presence, and absence of process failure.

Tests should reserve nonzero process exit assertions for runtime faults.  A participant missing a deadline, submitting malformed calls, exhausting attempts, or failing a council vote request is part of case state.  Those facts belong in HTTP responses, stdout summaries, events, and artifacts.
