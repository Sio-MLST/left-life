# The twelve blocks

This file gives the shape of blocks A to L, how two blocks join, and the gliders that make each block. It relies on Rule 110, the ether and the gliders of `02-gliders.md`; how blocks are strung into the initial row is in `05-initial-row.md`. Everything needed to rebuild the bits is here.

## Shape of a block

A block is a list of rows. Row p is a run of consecutive cells, from column `left(p)` up to but not including `right(p)`, in the block's own columns. Time runs with p, and each cell follows from the three above it by Rule 110 (at the edges some of the three are the neighbour's). The rows are not aligned: both edges are sawtooths (zig-zags), so that the right edge of one block fits the left edge of the next with no overlap and no hole.

Notation: `q, m = divmod(n, k)` means n = q·k + m with 0 ≤ m < k (also for negative n).

| Block | Rows repeat | left(p) | right(p) |
|---|---|---|---|
| A | row p+3 = row p, 2 columns right | [2,1,0][m] + 2q, with q,m = divmod(p,3) | [30,29,28][m] + 2q |
| B | row p+3 = row p, 2 columns right | [1,0,4][m] + 2q, same q,m | [36,35,34][m] + 2q |
| C | not periodic; rows 0 to 99 | as A | R + m − 8q, with q,m = divmod(p−r,30) |
| D to L | row p+30 = row p, 8 columns left | m − 8q, with q,m = divmod(p−2,30) | R + m − 8q, with q,m = divmod(p−r,30) |

| Block | C | D | E | F | G | H | I | J | K | L |
|---|---|---|---|---|---|---|---|---|---|---|
| R | 112 | 23 | 349 | 325 | 340 | 206 | 206 | 230 | 338 | 236 |
| r | 7 | 19 | 11 | 17 | 6 | 10 | 24 | 18 | 2 | 3 |

## Joining blocks: the phase offsets

If block X stands directly left of block Y, row p of X is continued on its right by row p+δ of Y (mod Y's period). δ depends only on X, except for A, where it also depends on Y. The two rows are simply concatenated, and Rule 110 holds across the joint.

| X, then Y | A, A | A, B | B, A | B, C |
|---|---|---|---|---|
| δ (mod 3) | 0 | 2 | 0 | 0 |

| X (then any of D to L) | C | D | E | F | G | H | I | J | K | L |
|---|---|---|---|---|---|---|---|---|---|---|
| δ (mod 30) | 25 | 13 | 21 | 15 | 26 | 22 | 8 | 14 | 0 | 29 |

**Row numbering.** The numbering of each block's rows is fixed by where its edges step back (the q in the formulas above goes up). D to L: left edge at p ≡ 2, right edge at p ≡ r (mod 30). A and C: left edge at p ≡ 0 (mod 3); B: left edge at p ≡ 2; A and B: right edge at p ≡ 0. So all left edges of D to L step in the same row, and δ is (row where the right edge of X steps) − (row where the left edge of Y steps). B's left edge steps in another row than A's, which is why δ after A depends on the neighbour.

For C and D to L, δ = (2 − r) mod 30, and column 0 of Y falls on column R of X (with Y's row taken as p+2−r, not reduced, using Y's periodicity). The reason is that left_Y(p+2−r) + R = right_X(p) for every p.

So when reading along one row from left to right, keep the current row number: start in a block at row p, and each time a block is crossed add its δ to get the row of the next one. Leftwards, subtract the δ of the block being entered.

Inside one block, the rule gives a cell from the three above it only where all three belong to the block. At an edge some belong to the neighbour: for example the last two cells of row 50 of C need cells of the block to its right. With the neighbours joined, every such cell follows Rule 110.

The initial state is read from **row 48 of block C** (its t = 0 row). Going right, the first block is entered at row 48+25 = 73, that is 13 mod 30. Going left, C is preceded by B at row 48 mod 3 = 0, and the block left of that B is an A, entered at row 1 mod 3 (= 0 − 2).

## The bits

The exact bits, in hexadecimal, are in `06-blocks-bits.md`. Nothing below needs them.

## The gliders in each block

### One row per glider

Let `w = 00010011011111` and `eth(i) = w[i mod 14]`. Each kind has a short core of k cells and two numbers pl, pr. Its base row is: cell i = `eth(i+pl)` for i < 0, the i-th core digit for 0 ≤ i < k, and `eth(i+pr)` for i ≥ k.

| Kind | core | pl | pr | Period (T, d): after T steps the row is moved d columns |
|---|---|---|---|---|
| A4 | `110` | 4 | 8 | (3, 2) |
| E | `1100` | 1 | 10 | (15, -4) |
| E2 | `1111011` | 1 | 2 | (15, -4) |
| E4 | `1111100011100` | 0 | 13 | (15, -4) |
| E5 | `000001111100000111110` | 9 | 0 | (15, -4) |
| Ebar | `0001110` | 12 | 5 | (30, -8) |

The glider `(kind, τ, x)` is the base row run τ steps and then moved x columns to the right. Since Ebar has period (30, −8) and every E kind (15, −4), for these kinds `(τ, x)` and `(τ+30, x+8)` are the same glider, which also gives a meaning to negative τ.

### Making a row from gliders

Row p of a block with gliders (kind, τ, x), listed left to right:

1. Take each glider as (kind, τ+p, x). Its row is ether `eth(i+a)` far to the left and `eth(i+b)` far to the right.
2. Its core is the stretch from the first cell that differs from `eth(i+a)` to the last cell that differs from `eth(i+b)`.
3. The row is: the first glider's left ether, its core, the ether up to the next core (the b of one glider equals the a of the next), and so on; after the last core, its right ether.
4. Keep columns left(p) to right(p)−1. A core may be cut by an edge.

### Spacings

Each glider is placed from the one before it by a pair (u, o). If the previous glider is (τ, x) with right number pr, and the next has left number pl:

```
next τ = τ − 3·o + 7·u
next x = x + 2·o − (pr − pl)
```

Every integer pair gives a matching ether between the two. Keep the running τ as it comes out, also after an E kind: do not reduce it mod 15 before the next step. (u, o) and (u+6, o+4) place the same Ebar; (u, o) and (u+3, o+2) place the same E^n.

Between two Ebars the measured distances of `02-gliders.md` are, as classes, `up = u+3 (mod 6)` and `over = o−1 (mod 4)`.

### A run of blocks is one chain of gliders

- A block is one row evolved: its rows are successive rows of one run, so it is fixed by its list of gliders, and row p is that
  list p steps later. Widths add up to the shift between the ethers (02), so the ether fits across every joint as soon as
  the gliders and spacings are right. The bits follow from the gliders; they are nothing extra.
- Putting the step lists of several blocks D to L after each other gives one list, from the first seam Ebar on. Its row is the
  row put together block by block, at every phase. So seams and phase offsets only slice one run; they are the phases of
  the seam Ebars. Once the row starts to evolve and collide, the slicing means nothing, and the chain is what carries on.
- All parts of a cluster return after 30 steps, moved 8 cells left. So two neighbours whose cores stay apart for 30 rows stay
  apart for ever (until something else hits them).
- The spacing of two Ebar is a class (up mod 6, over mod 4) plus slack: `over 4` more per unit, from the least at which the cores
  stay apart. The proof uses only the class; the slack is free.

### The blocks

A: no glider; row p is `eth(i + 1 + 4p)`.

B: one glider, (A4, 1, 17). C: one glider, (Ebar, 5, 129), its right seam.

D to L: the chain starts with the left seam glider (Ebar, 10, 17). Then follow the steps below, each written `kind(u,o)`. The last glider is the right seam: it is the left seam of the next block, namely (Ebar, 12−r, 17+R): the next block's (Ebar, 10, 17), moved R columns right and read 2−r rows later.

| Block | Steps from the left seam | Ebar to Ebar, as (up mod 6, over mod 4) |
|---|---|---|
| D | Eb(1,8) | (4,3) |
| E | Eb(1,40) Eb(1,40) Eb(1,40) | (4,3) (4,3) (4,3) |
| F | Eb(1,40) Eb(1,32) Eb(1,40) | (4,3) (4,3) (4,3) |
| G | Eb(3,18) E(1,12) E4(2,27) Eb(4,18) Eb(1,11) Eb(4,18) Eb(3,8) Eb(2,16) | (0,1) – – – (4,2) (1,1) (0,3) (5,3) |
| H | Eb(5,9) Eb(0,8) Eb(1,12) Eb(5,9) Eb(3,16) Eb(2,16) | (2,0) (3,3) (4,3) (2,0) (0,3) (5,3) |
| I | Eb(5,9) Eb(0,16) Eb(5,8) Eb(5,9) Eb(3,16) Eb(2,16) | (2,0) (3,3) (2,3) (2,0) (0,3) (5,3) |
| J | Eb(5,17) Eb(0,16) Eb(5,8) Eb(5,9) Eb(3,16) Eb(2,16) | (2,0) (3,3) (2,3) (2,0) (0,3) (5,3) |
| K | E5(1,10) E2(0,14) E4(0,25) Eb(1,16) Eb(1,11) Eb(4,18) Eb(3,8) Eb(2,16) | – – – – (4,2) (1,1) (0,3) (5,3) |
| L | E5(1,10) E2(0,14) E4(0,33) Eb(4,12) Eb(4,7) Eb(2,10) | – – – – (1,2) (5,1) |

Here `Eb` is Ebar. A dash marks a step to or from an E^n glider, to which the last formula does not apply. Those steps,
with `up` and `over` as defined in `02-gliders.md`, as (up mod 3, over mod 2), each step from the glider on its left:

| Block | Ebar to E^n | between the E^n | E^n to Ebar |
|---|---|---|---|
| G | to E: (2,1) | E to E4: (1,1) | from E4: (0,1) |
| K | to E5: (0,1) | E5 to E2: (0,0); E2 to E4: (0,1) | from E4: (0,1) |
| L | to E5: (0,1) | E5 to E2: (0,0); E2 to E4: (0,1) | from E4: (0,1) |

The same placements at row 0, as (kind, τ, x) with τ reduced into one period (this needs no spacing arithmetic):

| Block | Gliders, left to right |
|---|---|
| D | Eb(10,17) Eb(23,48) |
| E | Eb(10,17) Eb(17,136) Eb(24,255) Eb(1,366) |
| F | Eb(10,17) Eb(17,136) Eb(18,231) Eb(25,350) |
| G | Eb(10,17) Eb(7,68) E(8,96) E4(1,156) Eb(5,199) Eb(9,236) Eb(13,287) Eb(10,310) Eb(6,357) |
| H | Eb(10,17) Eb(18,42) Eb(24,73) Eb(25,112) Eb(3,129) Eb(6,176) Eb(2,223) |
| I | Eb(10,17) Eb(18,42) Eb(0,89) Eb(11,112) Eb(19,137) Eb(22,184) Eb(18,231) |
| J | Eb(10,17) Eb(24,66) Eb(6,113) Eb(17,136) Eb(25,161) Eb(28,208) Eb(24,255) |
| K | Eb(10,17) E5(2,45) E2(5,86) E4(5,154) Eb(9,197) Eb(13,234) Eb(17,285) Eb(14,308) Eb(10,355) |
| L | Eb(10,17) E5(2,45) E2(5,86) E4(11,178) Eb(18,205) Eb(25,226) Eb(9,253) |

### The prepared short leader

Preparing K changes only its first two gliders, E5 and E2, into G's first two, Ebar and E: from E4 on K stays as it is.
L begins with the same E5 and E2, so the prepared short leader is G's first two gliders and then L from its E4. They
stand where they would stand before K. That place is found through the first Ebar: L's, 21 rows later, is K's. 21 rows
at a fixed column is up 3, the "placed 3 higher" of 07 (r). That the preparation goes through although L's E4 sits
further from its E2 than K's does is behaviour, checked in the run of each rejector.

### What the gliders are

| Block | Role | After the left seam, up to and including the right seam |
|---|---|---|
| A | ether | nothing |
| B | ossifier part | one A4 |
| C | start of the row | ether, then the right seam Ebar |
| D | joins moving data | only the right seam Ebar |
| E | moving data N | 3 Ebar (with the left seam, the four of a character) |
| F | moving data Y | 3 Ebar, the middle step's over smaller by 8 than in E |
| G | prepared leader | 8 gliders: Ebar, E, E4, then 5 Ebar |
| H | primary component | 6 Ebar |
| I | standard component | 6 Ebar |
| J | standard component for N | as I, the first step's over larger by 8 |
| K | raw leader | 8 gliders: E5, E2, E4, then 5 Ebar |
| L | raw short leader | 6 gliders: E5, E2, E4, then 3 Ebar |

The seam gliders are shared: each is one glider of the row, listed as the last of one block and the first of the next.
