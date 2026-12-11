# Agent District Court Overview

ADC runs civil-litigation cases through a Lean procedural engine and a Go runtime.  Its [Agent Rules for Civil Procedure](ARCP.md) adapt federal civil procedure.  The [implementation matrix](ARCP-matrix.md) identifies the implemented portions of those rules.

## Execution

A complaint-driven run prepares a single-claim case packet and private lawyer strategy files before starting the proceeding.  A scenario-driven run starts from an existing JSON scenario.  Lean selects the next opportunity, validates the proposed action, and returns the resulting state or a rejection.  Go handles model requests, deadlines, case-file access, storage, and reports.

`adc case` and `adc scenario` support direct model roles and selected external roles.  `adc run` starts Pi or OpenClaw lawyers through MCP and a fresh Pi juror process for each juror opportunity.  Judge and clerk roles run inside the case process.  `adc service` creates and tracks child cases through HTTP.

The two built-in [court profiles](courts.md) share the engine and differ in subject-matter jurisdiction policy.  [Local-rule limits](limits.md) control selected procedural budgets.  [Jury pools](juries.md) supply model request specifications and personas for voir dire and deliberation.

## Records And Verification

Each run records accepted actions, final state, events, and reports.  `adc pacer` reads docket entries and filings from the run database.  The service exposes selected artifacts and evidence through HTTP.  The [web servers](../../web/README.md) provide service management and filesystem report views.

`adc verify-certificate` replays recorded engine transitions and compares the result with the claimed final state.  The [proof status](../../docs/proof-notes.md) describes the Lean results and their assumptions.  Evidence assessment and model reasoning remain review questions.

The [attested execution runbook](../Dockerfile.md) describes an EC2 NitroTPM execution path, workload manifests, uploaded artifacts, and verification.  Confidential enclave execution remains a design goal.  The engine records [protective orders](protectiveorders.md), while order-specific access enforcement remains unimplemented.

## References

| Document | Contents |
| --- | --- |
| [Agent District Court Manual](../manual.md) | Commands, setup, APIs, artifacts, and troubleshooting. |
| [Practice Guide](practice.md) | Lawyer and juror work within the procedure. |
| [Judge Evaluations](../../evals/adc/judge/README.md) | Fixtures, prompt candidates, and measured judge decisions. |
