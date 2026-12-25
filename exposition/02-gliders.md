# Rule 110, the ether, the gliders, and how distances are measured

This file gives the rule, the background, every glider, and the definitions of `up` and `over` with what follows from
them. Which collisions are used, and with what distances, is in `07-collisions.md`; block contents are in `06-blocks.md`.

## Rule 110

Cells are 0 (white) or 1 (black) on the integers. All cells change at once; a cell's new value depends on
(left, self, right):

| neighbourhood | 111 | 110 | 101 | 100 | 011 | 010 | 001 | 000 |
|---|---|---|---|---|---|---|---|---|
| new cell | 0 | 1 | 1 | 0 | 1 | 1 | 1 | 0 |

So a white cell becomes its right neighbour, and a black cell turns white only if both neighbours are black.
Coordinates are (t, x): time t downward, cell x to the right.

## Ether

Let `e = 00010011011111`, indexed 0..13. Ether is the row `e` repeated; write `e[n]` for index n mod 14. One step
moves it 4 cells to the left: cell i of the next row is `e[i+4]`. It recurs after 7 steps.

(t, x) is a space-time period of ether iff 14 divides x + 4t. These periods form the lattice spanned by

```
A = (3, 2)      B = (4, -2)
```

In the picture ether is a lattice of small white triangles, one per lattice point: 3 white cells with a black cell on
each side, then 2 white cells below (same left edge), then 1. A triangle's **position** (t, x) is the leftmost of its 3
top cells. Its left edge is vertical.

## Gliders

A glider is a pattern with ether on both sides that returns to itself after T steps, moved d cells: its period (T, d).
Its **base row** is given by (core, a, b), k = length of core:

```
cell i = e[i+a]   for i < 0
cell i = core[i]  for 0 <= i < k
cell i = e[i+b]   for i >= k
```

The **glider (g, s, X)** is the base row of g run s steps and then moved X cells right. Its phases are s = 0..T-1.

The **width** is (a - b) mod 14: the shift between the ether on the two sides. Widths add, so the widths of the gliders
in a stretch of row, summed mod 14, are fixed by the ether at its two ends. 14 is even, so the parity of the number of
odd-width gliders is fixed too.

Every glider period is also an ether period, `T = 3p + 4q`, `d = 2p - 2q`, written p A + q B below.

| glider | core | a | b | period (T, d) | p A + q B | width | slope d/T | role |
|---|---|---|---|---|---|---|---|---|
| A | `1` | 1 | 9 | (3, 2) | 1, 0 | 6 | +2/3 | acceptors and rejectors (three each); one in the halting collision |
| A^2 | `1` | 1 | 3 | (3, 2) | 1, 0 | 12 | +2/3 | related |
| A^3 | `1` | 1 | 11 | (3, 2) | 1, 0 | 4 | +2/3 | related |
| A^4 | `110` | 4 | 8 | (3, 2) | 1, 0 | 10 | +2/3 | ossifier: turns moving data into tape data |
| B | `1` | 1 | 7 | (4, -2) | 0, 1 | 8 | -1/2 | related |
| Bbar | `0100011001` | 3 | 9 | (12, -6) | 0, 3 | 8 | -1/2 | related |
| C1 | `111` | 1 | 6 | (7, 0) | 1, 1 | 9 | 0 | halting collision only |
| C2 | `0` | 6 | 3 | (7, 0) | 1, 1 | 3 | 0 | tape data |
| C3 | `11` | 4 | 7 | (7, 0) | 1, 1 | 11 | 0 | related |
| D1 | `1101110` | 4 | 7 | (10, 2) | 2, 1 | 11 | +1/5 | related |
| D2 | `000` | 9 | 4 | (10, 2) | 2, 1 | 5 | +1/5 | related |
| E (E1) | `1100` | 1 | 10 | (15, -4) | 1, 3 | 5 | -4/15 | part of leaders |
| E^2 | `1111011` | 1 | 2 | (15, -4) | 1, 3 | 13 | -4/15 | part of raw leaders |
| E^4 | `1111100011100` | 0 | 13 | (15, -4) | 1, 3 | 1 | -4/15 | part of leaders |
| E^5 | `000001111100000111110` | 9 | 0 | (15, -4) | 1, 3 | 9 | -4/15 | part of raw leaders |
| Ebar | `0001110` | 12 | 5 | (30, -8) | 2, 6 | 7 | -4/15 | moving data, invisibles, leaders, table components |
| F | `11011111010011` | 4 | 3 | (36, -4) | 4, 6 | 1 | -1/9 | appears iff the machine halts |
| G | `110111` | 5 | 9 | (42, -14) | 2, 9 | 10 | -1/3 | related |

Each row has exactly the stated period (no smaller one). "Related" gliders are not used by the construction.

- Gliders with the same letter have the same slope. C1, C2, C3 (and D1, D2) differ in the alignment across them.
- **A^n** is n closely packed A's acting as one glider: period of A, width 6n. For n <= 4 the base row is simply one
  black cell with a = 1, b = 1 + 8n (mod 14) (for n = 5 that row is not a glider); the A^4 row above is the same glider
  in another placing. A row with the
  period and width of A^n need not be closely packed (check the row distance below).
- **E^n**: width 11 + 8n (mod 14); n = 1, 2, 4, 5 are used. Its period is half that of Ebar. It contains, per period,
  one large white triangle of size 8 and n of size 5 (size = length of the top white run).

## up and over

Both are measured **from** a first glider **to** a second (left to right unless said otherwise), between one ether
triangle attached to each, both lying in the same stretch of ether. With Δ = (position of second) - (position of first)
= (Δt, Δx), where 14 divides Δx + 4Δt:

```
up   = (3Δx - 2Δt) / 14       count of diagonal rows of triangles (rows parallel to A), + = up and right
over = Δx / 2                 count of vertical columns of triangles, + = right
```

Both are integers, additive along chains in one ether. A step of -B is up 1; a step of A is over 1 with up 0; C2's
period A+B = (7, 0) is up -1, over 0. Conversely time t = 3*over - 7*up.

Notation: `A ^k A` or `C2 ^g C2` (raised number between gliders) is a distance, never a power: between A's it is `up`
between the facing rows, between C2's it is `over` between the facing columns. With this count two closely packed A's
(A^2) are at distance -1. Example: tape data `C2 ^18 C2 ^18 C2 ^14 C2` is four C2's; an acceptor `A ^4 A ^1 A` is
three single A's. For a **cluster** of parallel gliders, measure to or from the member that borders the ether in which
the measurement is made.

### Which triangles are attached

Positions (t, x) in the frame of the base row. L is used when the glider is the second of a pair (measured on its left),
R when it is the first. For (g, s, X) replace (t, x) by (t - s, x + X). Any period translate (add (T, d) to **both** L
and R) serves as well. For A^n each side may be translated separately (its period does not change `up`), and for C2 too
when only `over` is read; to carry a row through a C2, translate its two sides together.

| glider | L | R |
|---|---|---|
| A | (4, -3) | (4, 3) |
| A^2 | (4, -3) | (5, 5) |
| A^3 | (4, -3) | (3, 5) |
| A^4 | (3, -2) | (3, 8) |
| Ebar | (29, -16) | (53, -7) |
| C2 | (7, -6) | (9, 3) |
| C1 | (11, -3) | (11, 6) |
| E | (16, -9) | (26, -2) |
| E^2 | (12, -7) | (27, 2) |
| E^4 | (9, -8) | (34, 5) |
| E^5 | (21, -9) | (51, 6) |

Where these come from:

- **A^n**: the diagonal row of triangles next to the glider on each side. A closely packed A^n has, measured in the
  quantity 3x - 2t, a distance 18 + 4(n-1) from its L row to its R row. Only `up` matters. Columns above and below an
  A^n line up (its width is even), so `over` is taken straight through it, and crossing an A^n is like crossing n A's.
- **C2**: for `over`, the nearest column of complete triangles on each side (the table entries).
- **Ebar, rows**: on each side, the diagonal row that reaches farthest into the glider. To compute it: score a triangle
  by 30x + 8t (constant along Ebar's motion); over one period take the largest score among complete triangles of the
  left ether, the smallest among those of the right ether. This gives (38, -10) and (50, -9).
- **Ebar, columns**: the column (mod 4) is **not** that of the deepest triangle but one to its right. Keeping the row, add
  A = (3, 2) to the deepest triangle: once on the right, giving (53, -7), and 1 - 4 = -3 times on the left, giving
  (29, -16) (four columns fewer is the same column mod 4, and a triangle that is really there). It is the choice for
  which a C2 and an Ebar cross exactly when the Ebar is over 3 from the C2, and then also: outgoing Ebar to incoming C2
  is over 3, outgoing C2 to incoming Ebar is over 0, outgoing Ebar to outgoing C2 is over 2. All collision distances
  rely on it. The first of these three is read in the ether left of the whole collision, between the two L triangles;
  the second in the ether right of it, between the two R triangles; the third, below the crossing, R to L as usual.
  The L and R triangles of one Ebar lie in different ethers: R - L = (24, 9) is not an ether period. So taking a column
  from one to the other with nothing added, as in these readings, is a convention, good for a sum that enters and leaves
  the same Ebar. A reading between two triangles of one ether is taken directly and need not equal such a sum. Across the
  six Ebars of block H, from the L of the first to the R of the last is (up 5, over 3), while the five steps between
  neighbours add to (2, 0); across I or J it is (3, 3), while the steps add to (0, 0). The difference, (3, 3), is six
  times R - L read as (up -3/2, over 9/2), mod (6, 4).
- Ebar repeats every 6 of its rows and every 4 of its columns; its period (30, -8) is up -6, over -4.

### E^n

To and from an E^n, `up` and `over` are taken with the L and R triangles above, which are tied to its large triangles.
Let q = position of its size-8 triangle: (23, -9), (19, -7), (16, -8), (28, -9) for n = 1, 2, 4, 5. The size-5
triangles follow in a chain at q + (7, 3), then steps of (5, 2). Then

```
L = q + (-7, 0)              R = last size-5 triangle + (-4, 4)  =  q + (5n - 2, 2n + 5)
```

This fixes how L and R are **matched across** the glider, so `up` can be carried through it:
`up(x to y through E^n...) = up(x to first E^n) + up(E^n to next) + ... + up(last E^n to y)`, nothing added for crossing
an E^n. With this matching, in the prepared leader (Ebar, E, E^4, Ebar, ...) the second Ebar is up 0 (mod 6) from the
first; and in a raw leader (E^5, E^2, E^4, Ebar, ...) the first Ebar is up 0 from the Ebar just left of the E^5, up 3
for a raw short leader. Always translate L and R of an E^n together.

One period of E^n is up -3, over -2, so as an endpoint its readings are taken mod (3, 2), jointly. The classes in the
table below are weaker: up mod 3 and over mod 2 each by itself, which is all that A and C2 can tell apart.

### Carrying a row through a C2

The ethers on the two sides of a C2 differ, so which row on the right continues a row on the left is a convention: take
L = (10, -4) and R = (9, 3) as the matched pair. Then `up(x to y through C2) = up(x to L) + up(R to y)` for x left of
the C2, and in the other direction `up(y to x) = up(y to R) + up(L to x)`. An Ebar that crosses a C2 then reads up 4
from itself before to itself after (07, (h)). A carried reading says nothing by itself: the physical quantity is a
reading between two gliders in one ether, and in a sum that goes across a C2 and back the choice of L and R cancels.
In (h) the sum `up(A4a to outgoing Ebar2) = 5 + 4 + k + 4 = k + 1` is such a quantity.

### From placement steps to distances

`06-blocks.md` places each glider from the previous one by a pair (u, o): `s' = s - 3o + 7u`,
`X' = X + 2o - (b - a')`, where b is the right offset of the previous glider and a' the left offset of the next. The
measured distances are then:

| pair | up | over | classes |
|---|---|---|---|
| Ebar to Ebar | u + 3 | o - 1 | mod 6, mod 4 |
| Ebar to E | u + 1 | o + 1 | mod 3, mod 2 |
| E to E^4 | u + 2 | o | mod 3, mod 2 |
| E^4 to Ebar | u + 2 | o + 1 | mod 3, mod 2 |
| Ebar to E^5 | u + 2 | o + 1 | mod 3, mod 2 |
| E^5 to E^2, E^2 to E^4 | u | o | mod 3, mod 2 |

As exact numbers (not classes) a distance also depends on which period translates are taken.

## Why mod 6 and mod 4; the class of a pair

Writing a glider at another point of its own period changes nothing physically but changes a reading by its period:

| glider | its period as (up, over), up to sign |
|---|---|
| Ebar | (6, 4) |
| E^n | (3, 2) |
| A^n | (0, 1) |
| C2 | (1, 0) |

So two readings (up, over) describe the same pair of worldlines, up to a common shift of the ether lattice, iff they
differ by an integer combination of the two period vectors. The rule commutes with lattice shifts, so everything the
pair does, its collision included, depends only on this **class**. The number of classes is the determinant:

| pair | classes | what decides |
|---|---|---|
| Ebar, A^n | 6 | up mod 6 (moving the A changes only over) |
| Ebar, C2 | 4 | over mod 4 (moving the C2 changes only up) |
| E^n, A^n | 3 | up mod 3 |
| E^n, C2 | 2 | over mod 2 |
| A^n, C2 | 1 | only one way to collide |
| Ebar, E^n | - | same velocity: never meet, relative position fixed exactly |

In periods: gliders of periods (p1 A + q1 B) and (p2 A + q2 B) can collide in |p1 q2 - q1 p2| ways. A and B: one way.

**Spacing inside a cluster.** Ebar meets only A^n and C2. Shifting one Ebar by a displacement with up 0 mod 6 and over 0
mod 4 changes its class against none of them. So the spacing of two Ebars in a cluster is a class (up mod 6, over mod 4)
plus a slack no partner can see; the slack only moves where later crossings happen. For an E^n the classes are (up mod
3, over mod 2).

## Which collision happens first

In the (up, over) plane of one reference lattice, A^n material keeps its `up`, C2 material keeps its `over`, and Ebar or
E^n material moves along the direction (3, 2) (time = 3*over - 7*up). So all are straight lines. Take an Ebar (or E^n)
e, with an A-material glider a and a C2 c on its left, and set

```
D = 3 * over(c to e) - 2 * up(a to e)
```

D does not depend on which period translates are taken. (Moving only the column of an Ebar by 4 would change D by 12,
so the table's points are meant as written.) Following the lines, `time(e meets c) - time(e meets a) = 5D/2`: D < 0, e
meets the C2 first; D > 0, the A first. This compares the lines through the attached triangles of undisturbed gliders.
Gliders have finite width and crossings displace them, so for |D| small the statement is **open**. Missing: a number D0
such that the sign rule holds for the real run whenever |D| >= D0. It needs, for each kind of collision, how long before
and after the crossing of the lines the two gliders differ from free ones, and how far each is shifted in `up` and
`over` afterwards; then D0 has to be compared with the smallest |D| that occurs in the construction.
