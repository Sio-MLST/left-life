# Turing machine to tag system

This file turns a Turing machine and its two-way infinite, ultimately periodic tape into a tag system with deletion
number s that halts if and only if the machine halts, and proves that it does. It relies on nothing else.

## 1. The machine and its tape

States `psi_1 .. psi_m`, symbols `sigma_1 .. sigma_t`, and three tables on (state, symbol):

- `Upsilon(psi_i, sigma_j)`: the index u of the symbol written (`sigma_u`);
- `Delta(psi_i, sigma_j)`: left, right or halt;
- `Gamma(psi_i, sigma_j)`: the new state.

`Upsilon` and `Gamma` need not be defined where `Delta` is halt. The machine halts when it is in such a pair.

The machine is in state `psi_gamma`. The tape, from left to right, is

```
... (a_w .. a_1)(a_w .. a_1) | b_x .. b_1 [c] d_1 .. d_y | (e_1 .. e_z)(e_1 .. e_z) ...
```

Letters are symbol indices in 1..t and `[c]` is the head. The left period repeats for ever to the left, the right
period for ever to the right, and `w, z >= 1`. `x` and `y` may be 0. In the central part, index 1 is nearest the
head; `a_1` is the right end of the left period and `e_1` the left end of the right period.

## 2. Tag system

A tag system with deletion number s has one appendant for each symbol. A step reads the first symbol of the tape,
removes the first s symbols, and appends that symbol's appendant at the end. With fewer than s symbols on the tape
it halts.

## 3. The translation

Add two symbols, `sigma_(t+1)` (left end marker) and `sigma_(t+2)` (right end marker). The tables are not defined on
them. The deletion number is

```
s = t + 2
```

### 3.1 Alphabet

`4m + 3ms` symbols. For each state q: `H_q, L_q, R_q, R*_q` (the plain symbols), and `H_qj, L_qj, R_qj` for
j = 1..s (the subscripted symbols). There is no subscripted `R*`.

### 3.2 Rules

`X^n` is n copies of X, `[ ]` the empty word.

Plain symbols:

| Symbol | Appendant | Length |
|---|---|---|
| `H_q` | `H_q1 H_q2 .. H_qs` | s |
| `L_q` | `L_q1 L_q2 .. L_qs` | s |
| `R_q` | `R_q1 R_q2 .. R_qs` | s |
| `R*_q` | `R_q^s` | s |

`H_qj, L_qj, R_qj` for a machine symbol j <= t, with `u = Upsilon(q, j)`, `q' = Gamma(q, j)`:

| Symbol | Delta = left | Delta = right | Delta = halt |
|---|---|---|---|
| `H_qj` | `R*_q'^(s(s-u)) H_q'^j` | `H_q'^j L_q'^(s(s-u))` | `[ ]` |
| `L_qj` | `L_q'` | `L_q'^(s^2)` | `[ ]` |
| `R_qj` | `R_q'^(s^2)` | `R_q'` | `[ ]` |

For `H_qj` the length is `s(s-u) + j` in both directions.

End markers. The state does not change. Define

```
N = s^w + sum_{k=2..w} (s - a_k) s^(k-1)
M =       sum_{k=2..z} (s - e_k) s^(k-1)
```

| Symbol | Appendant |
|---|---|
| `H_q,t+1` | `H_q^(t+1+s-a_1) L_q^N` |
| `H_q,t+2` | `R*_q^M H_q^(t+2+s-e_1)` |
| `L_q,t+1`, `L_q,t+2` | `L_q^s` |
| `R_q,t+1`, `R_q,t+2` | `R_q^s` |

### 3.3 Initial tape

```
H_gamma^(1+s-c)  L_gamma^( s^(x+1) + sum_{k=1..x} (s-b_k) s^k )  R_gamma^( sum_{k=1..y} (s-d_k) s^k )
```

The counts are unary numbers, so the tape and the two end marker appendants are exponentially long in the lengths of
the central part and the periods (ways round this: 09).

## 4. Why it works

### 4.1 The two sides are numbers in base s

Give symbol `sigma_j` the digit `s - j`. Machine symbols then have the digits 2..s-1, all nonzero, the left marker
has digit 1 and the right marker digit 0.

- `A` = the number to the left of the head. Lowest digit: the cell next to the head. Highest: the left marker, 1,
  just beyond the last cell held.
- `B` = the number to the right of the head, in the same way. The right marker is digit 0, so it is the leading zero
  and costs nothing: B = 0 means that the next cell to the right is the marker.

The head symbol is not stored in any count. It is held in the alignment: which of every s consecutive symbols gets
read.

Writing u and moving right is `A' = sA + (s-u)` (push) and `B = sB' + (s-c')` (pop; c' is the new head symbol).
Moving left is the mirror image. A pop from B = 0 gives `s - c' = 0`, that is c' = s = t+2, the right marker. A pop
from A = 1 gives `s - c' = 1`, that is c' = t+1, the left marker.

### 4.2 The canonical tape

```
C(q, c, A, B) = H_qc H_q,c+1 .. H_qs  (L_q1 .. L_qs)^A  (R_q1 .. R_qs)^B
```

This is the word `(H_q1 .. H_qs)(L_q1 .. L_qs)^A(R_q1 .. R_qs)^B` with its first c-1 symbols already removed. It
stands for: state q, head on `sigma_c`, left number A, right number B. So A and B are held in unary as numbers of blocks, and
c-1 is the alignment.

### 4.3 Passes and alignment

Let the tape be a word W without its first p symbols, `0 <= p < s`. The next steps read the positions p, p+s,
p+2s, .. of W (counting from 0). When W is used up, the tape is the concatenation O of the appendants of the symbols
read, without its first p' symbols, where

```
p' = (p - |W|) mod s
```

since the last step also removes p' symbols of O. This is a pass. It holds if every step of it finds at least s
symbols. A segment can be treated on its own, the next one starting at offset `(p - length) mod s`. So:

- a segment whose length is a multiple of s leaves the offset unchanged, and gives length/s reads;
- a block `X_1 .. X_s` read at offset p gives one read, of `X_(p+1)`;
- a segment of length n with offset p < n <= p+s gives one read.

### 4.4 The initial tape becomes C(gamma, c, A, B)

The initial tape is `H_gamma^(1+s-c) L_gamma^(sA) R_gamma^(sB)` with

```
A = s^x + sum_{k=1..x} (s-b_k) s^(k-1)        B = sum_{k=1..y} (s-d_k) s^(k-1)
```

Offset 0. The H segment has length at most s, so one `H_gamma` is read, and the offset after it is
`-(1+s-c) mod s = c-1`. Then A reads of `L_gamma` and B of `R_gamma` append A L-blocks and B R-blocks, and the total
length is `1-c mod s`, so the new offset is c-1. The result is `C(gamma, c, A, B)`.

### 4.5 A step to the right (c <= t)

Pass 1 over `C(q, c, A, B)`. All three parts have lengths that are multiples of s, so the symbols read are `H_qc`,
then `L_qc` A times, then `R_qc` B times, and the offset stays c-1. The alignment has picked the rules of the pair
(q, c) for every symbol on the tape. The output is

```
H_q'^c  L_q'^(s(s-u))  L_q'^(s^2 A)  R_q'^B    =    H_q'^c  L_q'^(sA')  R_q'^B       with A' = sA + (s-u)
```

Pass 2, offset c-1.

- `H_q'^c`: one read (the last H), appending the H block. The offset becomes `(c-1-c) mod s = s-1`, whatever c was.
- `L_q'^(sA')`: A' reads, appending A' L-blocks. Offset s-1.
- `R_q'^B` with `B = sB' + r`, `r = s-c'`: the reads are at s-1, 2s-1, .., which makes B' of them, the remainder r
  being passed over. B' R-blocks are appended, and the offset becomes `(s-1-r) mod s = c'-1`.

The result is `C(q', c', A', B')`. The remainder r of the popped side, which is the symbol moved onto, has become the
alignment.

### 4.6 A step to the left (c <= t)

Pass 1 over `C(q, c, A, B)`, read as in 4.5, gives

```
R*_q'^(s(s-u))  H_q'^c  L_q'^A  R_q'^(s^2 B)
```

Pass 2, offset c-1. Write `A = sA' + r`, `r = s-c'`.

- `R*_q'^(s(s-u))`: s-u reads, appending `R_q'^(s(s-u))`, still plain. Offset c-1.
- `H_q'^c`: one read, appending the H block. Offset s-1.
- `L_q'^A`: A' reads, appending A' L-blocks. Offset `(s-1-r) mod s = c'-1`.
- `R_q'^(s^2 B)`: sB reads, appending sB R-blocks. Offset c'-1.

The tape is now `R_q'^(s(s-u))`, the H block, A' L-blocks, sB R-blocks, without its first c'-1 symbols. The next s-u
steps read `R_q'` only and remove exactly `s(s-u)` symbols, so the offset is kept, and each appends one R-block at
the end. The result is `C(q', c', A', sB + (s-u))`.

Why `R*`. The symbol written must be added to the right number, but it is produced by the H symbol, which is read
first, so it lands in front of H and L. It must reach the back without passing under a transition rule: left in front,
it is s-u blocks, never a multiple of s, and a following right move would turn it into that many symbols ahead of H
and upset the alignment. `R*_q'` delays it by one pass: it arrives in
front as plain `R_q'` when everything behind it is already subscripted, and reading those plain symbols moves it to
the back as ordinary R-blocks without applying any transition.

### 4.7 The left end (c = t+1, A = 0)

The tape is `C(q, t+1, 0, B) = H_q,t+1 H_q,t+2 (R-block)^B`. Pass 1, offset `t = s-2`, gives

```
H_q^(t+1+s-a_1)  L_q^N  R_q^(sB)
```

and `N = sA_1` with `A_1 = s^(w-1) + sum_{k=2..w} (s-a_k) s^(k-2)`: the cells `a_2 .. a_w` with a new marker on top.

Pass 2, offset t. The H segment has length `c + (s-a_1)` where c = t+1, so it gives one read (the H block), and the
offset after it is `(c-1 - c - s + a_1) mod s = a_1 - 1`. Then A_1 reads of `L_q` and B of `R_q` give
`C(q, a_1, A_1, B)`.

So one more left period has been laid down, the head is on `a_1`, the state and the tape of the machine are
unchanged, and there is a new marker further left.

### 4.8 The right end (c = t+2 = s, B = 0)

The tape is `C(q, s, A, 0) = H_qs (L-block)^A`. Let `E = sum_{k=2..z} (s-e_k) s^(k-2)`, so M = sE: the cells
`e_2 .. e_z`, with the marker as the leading zero. Pass 1, offset s-1, gives

```
R*_q^(sE)  H_q^(2s-e_1)  L_q^(sA)
```

Pass 2, offset s-1. The `R*` give E reads, appending `R_q^(sE)`. The H segment has length from s+2 to 2s-1, so with
offset s-1 it gives one read (the H block), and the offset becomes `e_1 - 1`. The L segment gives A reads, appending
A L-blocks. As in 4.6, the plain `R_q^(sE)` now in front is read in E steps, which append E R-blocks and keep the
offset. The result is `C(q, e_1, A, E)`.

The rules for `L_q,t+1` and `R_q,t+2` are never used, since A = 0 when the head is on the left marker and B = 0 when
it is on the right one. `L_q,t+2` and `R_q,t+1` are used, and reproduce their side unchanged.

### 4.9 Halting

If `Delta(q, c)` is halt, the first step of the pass over `C(q, c, A, B)` reads `H_qc`, and every later step reads
`L_qc` or `R_qc`, at offset c-1 in the L-blocks and R-blocks. All three have empty appendants. Nothing is appended,
the tape only shrinks, and the tag system halts. So from the halting head symbol on, every symbol read belongs to the
pair (q, c). This also holds for the first of the fewer than s symbols left at the end, if any are left: it is at the
same offset in the last block.

### 4.10 The invariant and the induction

`C(q, c, A, B)` is well formed if

1. A is 0, or in base s it is a leading 1 above digits all in 2..s-1;
2. the digits of B are all in 2..s-1 (B = 0 has none);
3. A = 0 if and only if c = t+1;
4. if c = t+2 then B = 0;
5. if c = t+1 then B >= 1.

It represents the machine configuration with state q in which the tape is as follows. For c <= t: the head is on c;
leftwards from the head come the digits of A from the lowest, below the leading 1, then the left period for ever;
rightwards the digits of B, then the right period for ever. For c = t+1 or t+2 it represents the same tape as the
result of 4.7 or 4.8.

Claim: the tag system, started on the initial tape, reaches a well formed C representing the initial configuration,
and from a well formed C:

| Case | What the tag system reaches | Machine |
|---|---|---|
| c <= t, move right or left | the C of 4.5 or 4.6 | one step |
| c = t+1 or t+2 | the C of 4.7 or 4.8, with c <= t | no step |
| c <= t, halt | a tape shorter than s | halted |

The first C is 4.4, and each row is 4.5 to 4.9. Well-formedness is kept: pushes add a digit `s-u` in 2..s-1, pops
remove the lowest digit and set c from it, and the period digits are in 2..s-1. After a left move the right number is
`sB + (s-u) >= 2`, which gives condition 5.

No step is short of symbols before halting. The first step of the initial pass and of a pass over C finds at least s
symbols: C has length `s-c+1 + s(A+B)`, and A + B >= 1 by conditions 3 and 5. Each later pass of 4.5 to 4.8 starts
with at least s symbols, since the output before it is at least 2s long. In every pass that is not halting, the first appendant already has at least s
symbols (`H_..`, `R*_q` or `R_q` in the tables above), so all later steps of the pass have enough. The reads of plain
`R_q` at the end of 4.6 and 4.8 open a further pass, and each appends s symbols.

Halting, both ways. If the machine halts, the induction reaches the C of the halting pair and the tag system halts. If
the machine never halts, every row above takes at least one tag step and reaches another well formed C, at most one
end marker case occurs between two machine steps (it leaves c <= t), and so the tag system runs for ever.
