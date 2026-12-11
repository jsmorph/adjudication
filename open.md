# Open Items

Work identified and not done, with the reason it was left.  Items are grouped by
where the decision sits.  Where a rationale was given, it is recorded; where an
item was deferred without one, that is stated too.  Findings that were
investigated and turned out not to be defects are in the last section, so they do
not get raised again.

Opened 2026-07-28 from a repository review and two live ARB runs on branch
`tidy`.  Supporting detail is in [the review](review.md) and
[the test notes](testnotes.md).

## Findings From The 2026-11-12 Review

| Work | Decision or repair needed |
| --- | --- |
| Per-principal MCP authorization | Define how credentials limit case, role, and council-member assignments.  Current bearer tokens grant server-wide access. |
| Protective-order file access | Define how an order's scope and target restrict file lists, text reads, byte reads, attachments, artifacts, and record views. |

The [review findings](review.md#2026-11-12) record source evidence and test results.

## Deferred by decision

### The vote threshold when council members fail

ARB fixes `required_votes_for_decision` at case start and never adjusts it.  When
the seated count drops below the threshold, `engine/Main.lean:610` closes the case
`no_majority` regardless of what the surviving members concluded.  In the Clerk
test case both survivors voted `demonstrated` and the result was still
`no_majority`.

ADC does the opposite.  `deriveVerdictFromJurorVotes?` caps the requirement at the
surviving sworn count through `effectiveMinimumConcurring`, so five agreeing
jurors can return a verdict after one of six fails.  An empty eligible panel
produces a hung jury.  A surviving panel can also hang when its votes remain split.

Both rules are defensible.  ARB's reads as a quorum requirement: the parties
agreed to a five-member body and a three-vote threshold, and agent failure does
not lower the bar.  ADC's reads as proceeding with the competent panel that
remains.  No document states that the divergence is deliberate;
`arb/docs/case-failures.md` describes ARB's mechanics without contrasting them
with ADC's.

Deferred at your instruction, 2026-07-28: "let's not address that jury stuff
now".  Changing ARB's rule would also invalidate the current decision-rule proofs,
which would need reworking.

### Council failure modes that capability screening would not catch

Three of the seven observed failures were not endpoint capability problems.  The
endpoints advertised `tools` and the models still could not complete the work.

| Model | Failure |
|---|---|
| `qwen/qwen3-30b-a3b-instruct-2507` | Called tools but could not satisfy the Pi `mcp` wrapper schema, which requires `args` as a JSON string.  The adapter returned `args: must be string` 99 times before the agent gave up. |
| `google/gemma-3-12b-it` | Returned empty content with no tool call. |
| `qwen/qwen3-30b-a3b-instruct-2507` | Timed out after 15m0s rather than erroring. |

The `args: must be string` case concerns the adapter argument format.  The observed model repeated invalid calls until the opportunity ended.  Whether the Pi `mcp` wrapper should accept an
object as well as a string is a question for the adapter rather than this
repository.

No decision taken.  The pool regenerated on 2026-12-11 contains neither model,
and each of its records voted in one Pi council replay
(`model-pool/docs/sampling-runbook.md`).

## Design questions with no decision yet

### `model-pool/config/`

Two files, `general_purpose_test_models.json` and `model_pool_context200k.json`,
are saved run records — a five-model test set and a recorded row selection with an
excluded-failure list.  They live in a directory the README documents as committed
input, and no tool reads either one.

Kept by your decision, 2026-07-28.  The README and manual now describe them as
retained reference sets rather than configuration, so the tree no longer
contradicts itself.  Deleting them remains available.

### `docs/attest-host.md` will drift

The document belongs to the `attest` repository and was copied here after the ten
links to `attest/dev-host.md` were found to point at a file that existed in
neither repository.  The copy resolves the links and covers every requirement the
adjudication documents claim it does.  Nothing keeps the two in step.

The alternative was a dead link.  Worth revisiting if `attest` gains a canonical
location for this document.

### Clerk status filter accepts any value

`runtime/service/clerk.go:173` filters the case list by exact string match with no
validation against known statuses.  `?status=bogus` returns HTTP 200 with an empty
list, which an operator cannot distinguish from "no cases in that state".

Noted but not changed: rejecting unknown values is a behavior change to an
operator API, and the current behavior is defensible as a filter that matches
nothing.

### Additional procedural limits

The [limits guide](adc/docs/limits.md) separates implemented policy fields and
judge overrides from proposed timing windows, extension caps, byte budgets, and
duplicate-material accounting.  The 2026-11-12 review replaced the earlier
proposal-only guide with the implemented schema and its remaining questions.

## Recorded in-repo, restated here for one view

[The judge eval plan](evals/adc/judge/plan.md) carries its own remaining work,
each entry with the condition that unblocks it.

| Work | Condition |
|---|---|
| A `deliver_jury_instructions` eval under `rules/rule51/` | The `settle_jury_instructions` scorer holds up on harder fixtures. |
| A Rule 59 post-trial relief suite | Lean exposes a grant-or-deny Rule 59 opportunity.  The path observed during planning is deterministic denial, which gives prompt iteration nothing to move. |
| Suites for default judgment, stays and bonds, protective orders | State builders exist for the postures those decisions need. |
| Harder Rule 60 fixtures | Independent of the above; the current set does not separate production from candidate v1. |

## Untested paths

The current `aar case` command waits for external Lawyer API clients.  Its parser
rejects `--attorney-model`.  The earlier review listed that option as an untested
path.  The Iran-airspace example now uses the supported `aar run` path.

Attested execution was not exercised, at your instruction: the environment is not
set up for it.

ADC and AARD were not run live at all.  Only their Go tests were executed.

## Settled, so they are not re-raised

`Result.Council` repeats the council roster without member status.  Left alone
deliberately: it records the council as constituted, and constitution and outcome
are separate facts.  The outcome is in `final_state` within the same file, and as
of `49f6a3a` also in `digest.md` and the Clerk `result` route.

`/health` on `aar service` returns 404.  This is not a defect.  The manual
attributes `/health` to the Case API and the MCP server, and `runtime/service/`
registers no such route.  My expectation was wrong.

`adc/runtime/casegen/prompts/complaint_draft_system.md:8` reports as a broken
Markdown link.  It is a `[label](path)` format template inside backticks,
instructing a model on link form.  A false positive in the link checker.

`confession.sig.b64` and `samantha_public.pem` report as broken links in the two
ADC example `situation.md` files.  Both are produced by the adjacent `sign.sh` and
excluded by the example `.gitignore`.  `ex1/README.md` runs `sign.sh` first and its
inputs table now marks both as generated.  `situation.md` is fed to the complaint
drafter, so build notes do not belong in it.

`adc/docs/voir-dire-journal.md` cites `scratch/experiment1/` paths for data that
was never committed.  Lines 7 and 8 already disclose this.  The data is no longer
on disk, so it cannot be committed now.  Left as written by your decision.

`lake` is at `~/.elan/bin` and absent from the non-interactive PATH, so `make
build` in `arb/` needs it prepended.  Environment friction rather than a
repository defect.
