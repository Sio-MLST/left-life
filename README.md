# Rule 110 is weakly universal, in Lean

Based on Matthew Cook's 2004 and 2009 papers.

**Unfinished.** The headline theorem, `rule110_weakly_universal` (`Rule110/Proof.lean`), rests on a `sorry`:
`halts_iff_signal` in `Open/Simulation.lean`. What it claims is in `Rule110/Claim.lean`.

## Start

1. Install [elan](https://github.com/leanprover/elan), then run `lake build`. There are no dependencies.
2. Read `exposition/01-overview.md`, then `exposition/10-map.md`: what is proved, what is open, what to try first.

| Folder | Holds |
|---|---|
| `Rule110/` | what is proved; no `sorry` here, though `Proof.lean` uses the one in `Open/` |
| `Open/` | statements not yet proved |
| `exposition/` | the construction and why it works; you should not need the papers |

## Working on it, alone or with an AI agent

- Know what a statement is for before you prove, change or remove it. A true statement is not always a useful one. A true
  one that nothing uses yet may be a bridge soon.
- A failed check or a `sorry` does not mean that a statement is false. If something is wrong, fix it or delete it.
- Do not simulate the machine. The tag system writes the tape in unary, so sizes are exponential. Argue by induction and
  let Lean check the finite, local facts.
- `#eval` and `found` prove nothing. If you lean on them, or a check is surprisingly fast or slow, look again.
- Keep to one strategy, and check that your work is new. If stuck, go back to chapters 07, 08 and 10.
- If a file is slow, profile it and act on the result. Look in `Rule110/Fast/README.md` first: a faster route for the
  same kind of computation may already be there.
- Watch that `Rule110/Claim.lean` still says what you think it says. A GitHub Action (`.github/workflows/front-door.yml`)
  builds the project on every push, and
  puts a warning on the run when a push changes it or `Proof.lean`. The warning blocks nothing.
