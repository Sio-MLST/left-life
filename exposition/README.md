# The construction

What you need to know to prove in Lean that Rule 110 is weakly universal. Complete and compact: every definition,
number, glider, spacing and collision, and why each step works.

**The Lean proof is not finished.** `10-map.md` says what is proved and what is open. Read `01`, then `10`, then `07` and
`08` as you need them.

| File | Holds |
|---|---|
| `01-overview.md` | The statement, the chain of reductions, what depends on what |
| `02-gliders.md` | Rule 110, ether, every glider used, how distances are measured |
| `03-tag-system.md` | Turing machine to tag system, and why it simulates |
| `04-cyclic-tag-system.md` | Tag system to cyclic tag system, multiples of six |
| `05-initial-row.md` | Tape and appendants to blocks to one row; the left side and v |
| `06-blocks.md` | The twelve blocks: which gliders at which spacings, and how blocks join |
| `06-blocks-bits.md` | Their exact bits in hexadecimal. A lookup table: don't read it through |
| `07-collisions.md` | Every collision used, (a) to (z), with all measured distances |
| `08-why-it-works.md` | The induction: every collision is the right one, in the right order, for ever |
| `09-extras.md` | Polynomial-time tag system, small machines, variations. Not needed for the theorem. |
| `10-map.md` | Where each panel of 07 and each step of 08 stands in Lean, and what is open |

## Conventions
- `up n` is the diagonal distance (arrow ↗), read mod 6 against Ē. `over n` is the vertical-column distance (arc ⌢),
  read mod 4 against Ē. Both are from the first glider to the second.
- Gliders are written `A4`, `C2`, `Ebar`, `E1` and so on. Blocks are plain capitals `A` to `L`; say "block A" wherever
  it could be confused with the glider.
- `x^n` is n copies. `[ ]` is the empty word. Formulas are plain text or code, not LaTeX.
- A statement asserted without a reason is marked **asserted**. One that we explain is followed by the
  reason. A reason we have not managed to complete is marked **open**, with what is missing.
