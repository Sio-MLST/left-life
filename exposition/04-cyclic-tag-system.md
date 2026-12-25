# Tag system to cyclic tag system

This file turns the tag system of 03 (deletion number `s`, alphabet `Phi`) into a cyclic tag system whose appendants all have lengths that are multiples of 6, and shows that it performs the same computation and stops when the machine does. It relies on 03 for the rules, the initial tag tape and the behaviour of the tag system; 05 turns the result into the initial row.

## Cyclic tag systems

A **cyclic tag system** (CTS) is a tape, a word of `Y` and `N`, together with a finite list of **appendants** `a_0, ..., a_(P-1)`, each a word of `Y` and `N`, possibly empty. The list is read cyclically. At step `k = 0, 1, 2, ...`:

1. delete the first symbol of the tape;
2. if it was `Y`, add `a_(k mod P)` at the end of the tape; if it was `N`, add nothing.

The list advances at every step, whichever symbol was read. A CTS stops only when its tape is empty.

## The encoding

**Order the alphabet.** Number the symbols of `Phi` as `phi_1, ..., phi_(4m+3ms)`: first the `4m` symbols without a tape symbol in the subscript, beginning with the `H`s (`phi_1 = H_psi1`, `phi_2 = H_psi2`, ...), then the `3ms` others. The `s` symbols `H_psi1sigma1, ..., H_psi1sigmas` are `phi_(4m+1), ..., phi_(4m+s)`. No other property of the order is used.

**Pad to a multiple of 6.** Add 0 to 5 dummy symbols `phi_(4m+3ms+1), ...`, each with the empty rule, until the number of symbols is a multiple of 6. From here on `|Phi|` is this padded number. Dummy symbols occur on no tape and in no right-hand side.

**Encode symbols.** `phi_i` becomes the word of length `|Phi|` with its only `Y` in position `i`:

```
enc(phi_i) = N^(i-1) Y N^(|Phi|-i)
```

A word of tag symbols is encoded symbol by symbol, and the results are concatenated.

**The appendant list** has `P = s*|Phi|` entries:

| index k (from 0) | appendant a_k |
|---|---|
| `0 .. \|Phi\|-1` | `enc(right-hand side of phi_(k+1))`, in the order of the alphabet (empty for the dummies and for halting rules) |
| `\|Phi\| .. s*\|Phi\|-1` | empty: `(s-1)*\|Phi\|` added appendants |

**The initial tape** is `enc` of the initial tag tape of 03. The list starts at `a_0`.

**The first appendant.** The rule of `phi_1` is `H_psi1 -> H_psi1sigma1 H_psi1sigma2 ... H_psi1sigmas`, that is `phi_(4m+1) ... phi_(4m+s)`. So

```
a_0 = N^(4m) Y N^(|Phi|-4m-1)  N^(4m+1) Y N^(|Phi|-4m-2)  ...  N^(4m+s-1) Y N^(|Phi|-4m-s)
    = N^(4m) Y [N^|Phi| Y]^(s-1) N^(|Phi|-4m-s)
```

Between two neighbouring `Y`s there are `(|Phi|-4m-i) + (4m+i) = |Phi|` symbols `N`. The length of `a_0` is `s*|Phi|`.

**The first appendant is never empty**, whatever the machine does: it encodes the rule of `H_psi1`, which always has `s >= 1` symbols. The row construction depends on this, since it has a prepared form only for a nonempty first leader (05, 06). A CTS whose first appendant is empty would need one more block, a prepared short leader.

**Lengths.** Every appendant is empty or a concatenation of words of length `|Phi|`, so every length is a multiple of `|Phi|`, hence of 6.

## One tag step is s*|Phi| cyclic steps

Let the CTS be at list position 0 with tape `enc(w)`, where the tag word `w = w_1 w_2 ...` has at least `s` symbols. Then `s*|Phi|` steps later it is at list position 0 again with tape `enc(w_(s+1) w_(s+2) ... followed by the right-hand side of w_1)`. That is one tag step.

Why:

- The next `s*|Phi|` steps read exactly `enc(w_1 ... w_s)`, which is on the tape from the start. Whatever is appended goes behind it.
- `enc(w_1)` is read at list positions `0 .. |Phi|-1`. If `w_1 = phi_i`, its only `Y` is read at position `i-1` and appends `a_(i-1)`, the encoding of the rule of `phi_i`. The `N`s append nothing.
- `enc(w_2), ..., enc(w_s)` are read at positions `|Phi| .. s*|Phi|-1`, where all appendants are empty. So their `Y`s append nothing. This is how the `s-1` symbols after the first are deleted without effect.
- `s*|Phi|` is the length of the list, so the position is back at 0.

By induction, after `n * s*|Phi|` steps the CTS tape is the encoding of the tag tape after `n` tag steps.

**The condition of at least `s` symbols.** While the machine has not halted, the compiled tag tape has at least `s` symbols before every tag step: every pass over the tape starts with at least `s`, and the appendant of its first read has at least `s`, so the later steps of the pass have enough (03, 4.10).

Without the condition, a shorter tape whose first symbol had a nonempty rule would still make the CTS append that rule.

## Halting

For the tag system of 03, halting means that from some point on it produces no more appendants: every symbol it reads has the empty rule. For the CTS, stopping means that its tape becomes empty. The two agree.

**The machine halts, so the CTS tape empties.** Once the tag system has read the halting head symbol, every symbol that it reads afterwards belongs to the same halting pair and has the empty rule (03). The symbols that it skips are read by the CTS at positions `>= |Phi|`, where nothing is appended either way. So after the CTS has passed the halting symbol's `Y`, it never appends anything again. Each step deletes one symbol, and the finite tape runs out. This includes the case where fewer than `s` encoded symbols remain: their rules are empty too.

**The machine does not halt, so the CTS tape never empties.** The tag tape keeps at least `s` symbols, so every block of `s*|Phi|` steps starts with enough tape to be carried out in full.

In the row, the event detected is this "no more appendants" (07 (z), 08).

**A nonempty appendant in every cycle while running.** Every rule of a symbol read by a non-halting machine is nonempty; the empty rules are those of halting pairs and of dummies. So each pass through the whole list, which is one tag step, appends the nonempty appendant `a_(i-1)` for its front symbol `phi_i`, with `i-1 < |Phi|`. If two successive passes append at indices `k` and `k'`, both below `|Phi|`, then `s*|Phi| - k + k' - 1 <= s*|Phi| + |Phi| - 2` appendants lie between them. Before the first one there are fewer than `|Phi|`. Hence fewer than `2*s*|Phi|` consecutive appendants are ever rejected or empty. The left side of the row needs such a bound (the number `v`, 05).

## Starting from another system

A tag system, or a CTS whose appendant lengths are all multiples of 6, can be fed in directly, without the earlier conversions (examples in 09). The left side of the row then also needs a bound on the number of consecutively rejected or empty appendants (05).

**General six-fold expansion.** Take any CTS with appendants `b_0, ..., b_(p-1)` and tape `w`. Let `h` replace every symbol `x` by `x N N N N N`. The new system has

- `6p` appendants: `a_(6k) = h(b_k)`, and `a_(6k+1), ..., a_(6k+5)` empty;
- tape `h(w)`.

Every appendant has a length that is a multiple of 6. From list position `6k` with tape `h(w)`, the first step reads `w_1` and appends `h(b_k)` if it is `Y`. The next five steps read the five `N`s and append nothing. So after 6 steps the tape is `h` of the original tape after one step, and the position is `6(k+1) mod 6p`. Every sixth step of the new system is a step of the original, and the new tape empties exactly when the original one does, at 6 times the step number. If `b_0` is nonempty, so is `a_0`.

## Why multiples of 6

Lengths are counted in CTS symbols. An appendant is **rejected** when its leader meets an `N` of the tape, so that it is not appended. Its length then has to be:

- **even**, so that the leader following the rejected appendant hits the next tape symbol correctly (07 (y));
- **a multiple of 3**, so that the invisibles produced by that collision pass through the ossifiers (07 (o)).

Together: a multiple of 6. The distance calculations behind both are in 08. The empty appendant has length 0 and qualifies.

The requirement concerns only appendants that can be rejected. An appendant whose length is not a multiple of 6 is allowed only if the CTS always appends it; otherwise the construction does not work. The construction above makes every length a multiple of 6, which is the safe choice.
