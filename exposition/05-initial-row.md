# The initial row

This file says how the tape and appendant list of a cyclic tag system (`04-cyclic-tag-system.md`) become one infinite row of Rule 110, using the twelve blocks `A` to `L`. The bits, row offsets and phase offsets of the blocks are in `06-blocks.md`, gliders and distances in `02-gliders.md`, the glider-level collisions in `07-collisions.md`, and the proof that the row behaves correctly in `08-why-it-works.md`.

## Input

- A cyclic tag system: a tape, which is a word over `{Y, N}`, and a cyclic list of appendants, each a word over `{Y, N}`.
- The tape is not empty.
- The first appendant is not empty (otherwise see "First appendant empty").
- Every appendant has length a multiple of 6 (the empty one included, length 0).

An appendant whose length is not a multiple of 6 is allowed only if the system always appends it (never rejects it); otherwise the construction fails. The safe course is that every length is a multiple of 6. Two things need it: the leader that follows a rejected appendant must hit the next character of tape data correctly, which needs the rejected appendant to have even length; and the invisibles it then emits must pass through the ossifiers, which needs a length divisible by 3. Both are derived in `08-why-it-works.md`.

## Layout

The row has three parts.

```
... periodic left part | central part | periodic right part ...
    ossifiers          | the tape     | the appendant list
```

| Part | Blocks | Content | Motion |
|---|---|---|---|
| left | `A`, `B` | ossifiers: `A^4` gliders in ether | right |
| central | `C` to `G` | the tape as moving data, then a prepared leader | left |
| right | `H` to `L` | leaders and table data, the appendant list repeated | left |

Tape data (stationary `C2`s) is not in the initial row. It is made at run time, when ossifiers hit moving data.

The tape is put in as moving data, not as tape data, for three reasons: only two slopes of glider then occur in the initial row (`A` material and `Ebar` material); each glider only has to be placed relative to its immediate neighbours; and the tape word does not have to be reversed. Order: in the central part the moving data stand in tape order, first character leftmost. Ossifiers come from the left, so the first one reaches the leftmost character. The next character, still moving left, crosses the tape data so made and meets the second ossifier further left, and so on. So as tape data the first character ends up rightmost, where the leader coming from the right meets it first.

## The blocks as glider clusters

| Block | Period in rows | What it is |
|---|---|---|
| `A` | 3 | empty ether |
| `B` | 3 | one `A^4` in ether |
| `C` | none | the starting block: ether, ending on the right with a seam `Ebar`; holds the row `t = 0` |
| `D` | 30 | the glue between two adjacent pieces of moving data |
| `E` | 30 | moving data `N`, counting the `Ebar`s at both its seams |
| `F` | 30 | moving data `Y`, counting the `Ebar`s at both its seams |
| `G` | 30 | a prepared leader |
| `H` | 30 | a primary component |
| `I` | 30 | a standard component |
| `J` | 30 | a standard component with a wider gap before it (the spacing from the previous component is larger) |
| `K` | 30 | a raw leader |
| `L` | 30 | a raw short leader |

Glider clusters and what they stand for:

- **Ossifier**: four `A^4`, one in each `B`, separated by pure ether in `A` blocks. One ossifier turns one character of moving data into one character of tape data.
- **Moving data** (one character): four `Ebar`s. The character is in the gap between the middle two: wider means `N`, narrower means `Y`. (In tape data, four `C2`s, it is the reverse: narrow middle gap `N`, wide `Y`.)
- **Table data** (the appendants): one character is two components. `II` is a `Y`, `IJ` is an `N`: the wider spacing before `J` means `N`.
- **Leader**: stands before each appendant and consumes one character of tape data. A raw leader becomes a prepared leader by absorbing the acceptor or rejector that arrives from the previous leader's collision; only a prepared leader can read tape data. The leader `G` is already prepared, since no earlier collision exists to prepare it.
- **Primary component**: the first component after a leader, in place of a standard one.
- **Short leader**: the leader of an empty appendant.

Cluster membership at the seams: two adjacent blocks from `D` to `L` share one `Ebar` in their common seam. In `H` to `L` (and likewise the leader in `G`), the block's cluster runs from the first glider wholly inside the block through the `Ebar` of the right seam. The `Ebar` of the left seam is not a member: it is the last `Ebar` of the previous cluster, and it fixes where this cluster stands relative to the previous one. `D` has no glider of its own; only the two seam `Ebar`s of its neighbours pass through it, and it sets the distance between consecutive pieces of moving data.

## Joining blocks

Each block is a strip of space-time, that is, a list of rows (cell strings) with a left and a right edge in each row. Rows of different blocks, and different rows of one block, differ in length.

| Edge | Shape, going forward in time | Used on |
|---|---|---|
| along an `A` | 1 cell left on 2 rows of every 3, 4 cells right on the third (net 2 right) | `A`, `B`, left edge of `C` |
| along an `Ebar` (zig-zag) | 1 cell right on 29 rows of every 30, 37 cells left on the thirtieth (net 8 left) | right edge of `C`, both edges of `D` to `L` |

Every zig-zag has an `Ebar` running down its middle, so two of these blocks always join at an `Ebar`. The edges follow gliders, so the right edge of one block and the left edge of the next fit like jigsaw pieces: no overlap, no hole. The tops and bottoms of neighbouring blocks generally do not line up, and need not.

A block other than `C` is periodic: row `p + P` equals row `p`, shifted `d` cells, where `(P, d)` = `(3, +2)` for `A` and `B` and `(30, -8)` for `D` to `L`. So row indices are taken mod `P`; call the index the phase.

To build the row `t = 0`:

1. Start with the row of `C` marked `t = 0`.
2. Go right block by block. The piece taken from each block is the one of its rows that continues the current horizontal line across the seam. If block `b` is entered at phase `p`, the next block is entered at phase `p + delta(b)` (mod 30), where `delta(b)` is a fixed vertical offset between `b`'s right zig-zag and its left one. So the only state carried along is the phase.
3. Go left from `C` in the same way, subtracting the offsets, with phases mod 3. Here the offset also depends on which block stands to the right (the table in `06-blocks.md`), only because `A` and `B` number their rows from different places.

Hence a program needs only, for each block, one period of rows (3 or 30 strings) and its phase offset, plus the `t = 0` row of `C` and the starting phases on its two sides (`06-blocks.md`).

The result is one row of a single space-time: fitting along the seams means each block continues the neighbouring blocks' gliders and ether, and what a run does with the row is then determined by the gliders in it and their spacings.

## Central part

Write `C`, then for each tape character, in order, `ED` for `N` and `FD` for `Y`. Then change the last `D` into `G`.

Tape `NNYN` gives `C ED ED FD EG`.

## Right part

For each appendant in list order:

1. Replace each `Y` by `II` and each `N` by `IJ`.
2. Replace the first `I` by `KH`. An appendant that is empty has no first `I`; it becomes `L`.

Concatenate the results in list order, then move the initial `K` of the first appendant to the very end. The resulting sequence is repeated for ever to the right of the central part.

The list `{YN, NYYN, empty, empty}` (to illustrate the substitution; its lengths are not multiples of 6) gives `HIIJKHJIIIIIJLLK`.

Why the `K` is moved: the leader of the first appendant in the first pass is already there, as the prepared leader `G`. The `K` at the end of each repetition is the first appendant's leader for the next pass.

## Left part

Written left to right, ending next to `C`, the unit below is repeated for ever to the left:

```
A^v B A^13 B A^11 B A^12 B
```

So going leftward from `C` one meets `B`, twelve `A`, `B`, eleven `A`, `B`, thirteen `A`, `B`, `v` copies of `A`, and then the same again. Each unit holds four `A^4`: one ossifier.

Exactly: across k blocks `A` the next `A^4` is `up 5 + 6k`. Inside an ossifier these are 83, 71, 77; from one ossifier to the next
`5 + 6v`. Across `C`, the first `Ebar` of the tape is `up 17` from the last `A^4`: class 5, so it is ossified. In the central part every
step from `Ebar` to `Ebar` is `up 4, over 3`, so each is ossified in turn, one ossifier per character.

The counts 13, 11, 12 and `v` affect only when the `A^4`s arrive, not how they collide. One block `A` is 28 cells wide (two ether periods), which adds exactly `↗ 6` to the distance between the `A^4`s on either side of it, and `A^4` against `Ebar` depends only on `↗` mod 6. So any number of `A`s gives the same class.

## The number v

```
v = 76 * (total number of Y in all appendants)
  + 80 * (total number of N in all appendants)
  + 60 * (number of nonempty appendants)
  + 43 * (number of empty appendants)
```

`v` blocks `A` are a conservative estimate of **twice the total vertical height of all the table data, leaders included**, that is, of one whole pass through the appendant list.

Vertical height means time at a fixed column, which is what stationary tape data experiences. `Ebar` material moves 8 cells left per 30 rows, so a block of average width `w` cells takes `w * 30/8` rows to go by. `A` material moves 2 cells per 3 rows, so each block `A` (28 cells) delays the next ossifier by `28 * 3/2 = 42` rows.

| Block | `H` | `I` | `J` | `K` | `L` |
|---|---|---|---|---|---|
| Average width in cells | 208 2/15 | 211 13/15 | 234 4/15 | 338 | 236 4/15 |
| Height in rows | 780.5 | 794.5 | 878.5 | 1267.5 | 886 |

| Coefficient | Estimates | Twice the height, in units of 42 rows |
|---|---|---|
| 76 | one `Y`: `II` | `2 (794.5 + 794.5) / 42 = 75.7` |
| 80 | one `N`: `IJ` | `2 (794.5 + 878.5) / 42 = 79.7` |
| 60 | extra for a nonempty appendant: `KH` in place of one `I` | `2 (1267.5 + 780.5 - 794.5) / 42 = 59.7` |
| 43 | one empty appendant: `L` | `2 * 886 / 42 = 42.2` |

Each coefficient is the last column rounded up. The sum ignores the `B`s and the other 36 `A`s of the unit, which only increase the spacing.

### What v must achieve

Ossifiers must not hit tape data by mistake while the system is running. Each ossifier is used up turning one character of moving data into tape data. An ossifier that finds no moving data ahead of it goes on into the tape data, and that is the collision that signals halting. So the k-th ossifier to arrive must find a k-th character of moving data (the initial tape's characters first, then the appended ones in order): ossifiers must not arrive faster than moving data is produced. This asks for `v` to be large enough; a larger `v` does no harm to a running system, since moving data simply travels further left before it is ossified, staying ahead of the next leader.

The formula relies on this: **in every cycle through the appendant list at least one nonempty appendant is appended, unless the system is halting.** A cyclic tag system compiled from a Turing machine as in `03-tag-system.md` and `04-cyclic-tag-system.md` has this property.

**Asserted:** that twice the height of one pass is enough. It is offered as a rough, deliberately generous estimate, with no inequality derived from the collision geometry.

**Open:** what happens at halting needs more than a lower bound on `v`. Appending stops and the tape is rejected away. The halting collision (an ossifier hitting tape data) happens only if an ossifier arrives before the whole tape is gone; if the tape is all rejected first, the collision is instead between a prepared leader and an ossifier. The claim that ossifiers eventually hit tape data after halting is given no argument. Missing: a proof that for the compiled systems, with this `v`, enough tape remains when the next ossifier arrives (or a different halting signal).

### Other systems

- A tag or cyclic tag system given directly: if there is a bound on the number of consecutive appendants that are rejected or empty, a suitable constant `v` can be chosen from that bound, and the left part stays periodic. No formula for it is given.
- No such bound: this construction cannot work with a periodic left part. A left part in which `v` grows linearly from one ossifier to the next does: the tape grows at most linearly in time, and its length bounds the number of characters that can be rejected in a row.

## Why the two sides are periodic

The blocks are periodic in their phase, and each block changes the phase by its own fixed offset. So one full pass through a repeated sequence of blocks changes the phase by a fixed amount `s`, the sum of the offsets, whatever phase the pass began with. After finitely many passes the phase is back where it began, and from there the bits repeat.

- **Right:** phases are mod 30, so the row repeats after at most 30 copies of the block sequence (exactly `30 / gcd(30, s)`).
- **Left:** phases are mod 3, and the row repeats after exactly three copies of `A^v B A^13 B A^11 B A^12 B`, for every `v`: passing a run of `A`s changes nothing, and passing one `B` together with the `A`s beside it changes the phase by the same nonzero amount mod 3 each time. Four such steps per unit are again nonzero mod 3.

So the initial row is: a sequence of bits periodic to the left, a finite central sequence, and a sequence periodic to the right.

## First appendant empty

The rules above give no block for this. A **prepared short leader** is then needed in place of `G`: `L` modified exactly as `K` is modified to give `G`. Its bits are not given. (By analogy with the `K` rule, the `L` of the first appendant would then move to the end of the right-hand sequence; this is an inference.) Compiled systems are arranged so that the first appendant is not empty, so the case does not arise for them.

## Worked example

Tape `YN`; appendants `(YYNNNN, empty)`.

Central part: `Y` gives `FD`, `N` gives `ED`, the last `D` becomes `G`:

```
C F D E G
```

Right part:

| Step | First appendant `YYNNNN` | Second (empty) |
|---|---|---|
| substitute | `II II IJ IJ IJ IJ` | |
| first `I` becomes `KH` | `KH I II IJ IJ IJ IJ` | `L` |

Concatenated, with the first `K` moved to the end:

```
H I I I I J I J I J I J L K
```

Left part: there are 2 `Y`, 4 `N`, 1 nonempty and 1 empty appendant, so `v = 76*2 + 80*4 + 60 + 43 = 575`.

The whole block string:

```
... [A^575 B A^13 B A^11 B A^12 B]  C F D E G  [H I I I I J I J I J I J L K] ...
     repeated leftward                          repeated rightward
```

The initial row is the line `t = 0` of `C` continued through these blocks in both directions by the phase rule.
