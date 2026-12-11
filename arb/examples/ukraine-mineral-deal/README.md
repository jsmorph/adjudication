# Ukraine Mineral Deal Polymarket Dispute

This example input directory is based on the disputed Polymarket resolution of:

https://polymarket.com/event/ukraine-agrees-to-give-trump-rare-earth-metals-before-april

The market asked whether Ukraine would agree to Trump's mineral deal before April 2025. The Polymarket page shows a final Yes outcome after two disputed Yes proposals. The dispute is useful for Agent Arbitration because it is a compact contract-interpretation and source-rule case:

- the written deadline was March 31, 2025, 11:59 PM ET;
- the rule required a U.S.-Ukraine agreement explicitly involving Ukrainian rare earth elements;
- the resolution source was official information from the governments of the United States and Ukraine;
- contemporary reporting said the market resolved Yes despite no official agreement having been reached;
- later official U.S. source material identifies April 30, 2025 as the date of the agreement.

The directory follows the `examples/ex03` pattern: `situation.md` states the proposition, and the remaining `.txt` files provide the starting record. The checked-in `complaint.md` supplies the current run input.  `aar complain` can regenerate it from `situation.md`.

From `arb/`, after building `.bin/aar`, set `OPENROUTER_API_KEY` and provide Codex auth or `OPENAI_API_KEY` for the lawyers:

```bash
.bin/aar run \
  --complaint examples/ukraine-mineral-deal/complaint.md \
  --out-dir out/ukraine-mineral-deal-r1
```

The starting packet omits the UMA voting record, primary Discord clarification, and direct Ukrainian government source excerpt.  Lawyers can investigate those gaps during the evidence phases.
