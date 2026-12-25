# Extras

Example inputs, small Turing machines that run Rule 110, a polynomial-time Turing machine to tag system step, and
variations on the gliders. None of it is needed for the theorem; it relies on 03, 04, 07 and 08 only where named.

## 1. Inputs that skip the Turing machine

A tag system, or a cyclic tag system whose appendant lengths are multiples of 6, can be compiled directly.
Tag systems below delete 2 symbols: read the first, delete two, append its word.

| System | Rules | Start | Computes |
|---|---|---|---|
| tag | `a->c, b->d, c->ae, d->bf, e->ccd, f->ddd` | `c d^(x-1)` | 3x+1 problem: x -> x/2 or (3x+1)/2 |
| tag | `a->cy, c->a, y->aaa` | `a^x` | the same |
| cyclic tag | `{YYYYYY, [ ], NNNNNN, [ ]}` | `Y` | already in multiple-of-6 form |

Any cyclic tag system can be brought to that form (04).

## 2. Polynomial size of the compiled input

The Turing machine to tag system step of 03 can produce exponentially long words. Both cases are avoidable:

- A rule exponential in the tape's period: instead of one new symbol that extends the tape by a whole period, use many
  new symbols, each extending it by a bounded amount.
- A start tape exponential in the machine's start tape: add states to the Turing machine that first write that tape
  and position the head.

With both, compilation takes polynomial time and gives a Rule 110 start row of polynomial size. Running time is still
exponential, because the tag tape holds the Turing tape in unary. Section 4 removes that.

## 3. Small Turing machines that run Rule 110

Running the compiled row on a small machine gives small universal machines: the program grows, the machine only has
to do Rule 110. Each machine sweeps back and forth over an ever wider stretch, and each rightward sweep computes one
more row. The tape is periodic on both sides; those periodic parts correspond to periodic paths through space and time
at the two sides of the Rule 110 evolution. A general Rule 110 start row is encoded much like the examples; to
compute more than ether, put gliders in the central or the periodic parts. The encodings are not spelled out.

Entries are `write, new state, move`; `X` is never used.

**2 states, 5 symbols** (`0`, `1`, `0^2`, `1^2`, `≠`; the last three are single symbols)

| | 0 | 1 | 0^2 | 1^2 | ≠ |
|---|---|---|---|---|---|
| S0 | 0^2,S0,L | ≠,S1,L | 0,S0,R | 1,S1,R | 1,S0,R |
| S1 | ≠,S0,L | 1^2,S1,L | X | 0,S1,R | 1,S0,R |

**3 states, 4 symbols**

| | 0R | 1R | 0L | 1L |
|---|---|---|---|---|
| Sx0 | 0L,Sx0,R | 1L,S01,R | 0R,Sx0,L | 1R,Sx0,L |
| S01 | 1L,Sx0,R | 1L,S11,R | X | X |
| S11 | 1L,Sx0,R | 0L,S11,R | X | X |

**4 states, 3 symbols** (`B` is a third symbol)

| | 0 | 1 | B |
|---|---|---|---|
| Sx0 | 0,Sx0,R | 1,S01,R | 0,SB,L |
| S01 | 1,Sx0,R | 1,S11,R | X |
| S11 | 1,Sx0,R | 0,S11,R | X |
| SB | 0,SB,L | 1,SB,L | 0,Sx0,R |

**7 states, 2 symbols**

| | 0 | 1 |
|---|---|---|
| Sx0 | 0,Tx0,R | 1,T01,R |
| S01 | 1,Tx0,R | 1,T11,R |
| S11 | 1,Tx0,R | 0,T11,R |
| SL | 0,Tx0,L | 1,Tx0,L |
| Tx0 | 1,Sx0,R | 0,SL,L |
| T01 | 1,S01,R | X |
| T11 | 1,S11,R | X |

Start tapes that produce ether (`[w]^∞` repeats outwards; `(s)` is the head's cell):

| Machine | State | Tape | Where row k is, after a rightward sweep |
|---|---|---|---|
| 2x5 | S0 | `[0^2 0 1 0]^∞ (0^2) [≠ 1 ≠ 1 0^2 0^2]^∞` | the 0/1 cells; rows stay in place |
| 3x4 | Sx0 | `[0L 1L 0R]^∞ (0L) [0L 1L 1R 0R 0L]^∞` | the digit of each symbol |
| 4x3 | Sx0 | `[B 0 1]^∞ (B) [B 1 1 1 1 1 0 B]^∞` | the 0/1 cells |
| 7x2 | S11 | `[110011]^∞ (0) [1011010010]^∞` | every second cell (the start cell's parity) |

In the last three the row moves one row cell to the right per step (two tape cells in the 7x2 machine).

## 4. A tag system that simulates a Turing machine in polynomial time

**Simulated machine.** Circular tape over two symbols, A and B. In one step it reads the symbol under the
head, writes one or two symbols in its place, changes state, and moves right. A head that only moves right is enough
on a circular tape (as a machine simulating a cellular automaton reads the old row and writes the new one in one pass,
adding cells at the wrap-around point).

**Why unary is hard to avoid.** The head of a tag system knows only its alignment, a few bits shared by a whole pass, and what
it learns is the summed effect of the pass before. So it cannot tell which symbols are neighbours, and without order the
only plain encoding is unary, which is exponentially long. The method below gets round this.

**Idea.** To find the next tape symbol, halve the candidates again and again: each cycle removes every second
remaining one, and after log n cycles only the first is left. To know when that is, keep on the tape a **counter** of n
units, n a power of two, at least the number of tape symbols, and halve it in step; an odd count appears first when
one unit is left. A **growth flag**, set at the start and cleared when an odd number of tape symbols shows up, tells
whether the tape length is exactly n; if it is still set and the tape grows, the counter is doubled.

### 4.1 Symbols

Deletion number 2. Every symbol also carries the Turing state (k states) and the stage (6), so up to 6k copies of each
letter exist; not all are used. Indices are omitted below.

| Letters | Meaning |
|---|---|
| H h | head |
| P Q | head that has read A, B |
| A a B b | tape symbol A, B |
| C c D d | eliminated A, B |
| U u X x | counter unit, eliminated unit; flag set |
| V v Y y | the same two with the flag cleared |
| `-` | filler that is never read; empty appendant |
| `0` | empty appendant; may be read |

Lower case exists so that it is visible which half of a pair is read.

**Parity.** A pass reads every second symbol. An appendant of odd length therefore switches, for everything after it,
whether the next pass reads the first or the second symbol of each pair; an even one does not. So live symbols are
given odd-length appendants in the pass before they are to be halved, eliminated ones even-length appendants. The
parity of the whole word decides where the following pass starts.

**Start.** Stage 2, one state: `H h`, then each tape symbol doubled (`A A` or `B B`) starting with the one under the
head, and somewhere among these pairs, before or after any of them, one block of n pairs `U u`.

**Order of stages.** 2, 3, 4, then back to 1, 2, 3, 4, ... until one tape symbol is isolated; then 4 goes to 5, 6,
and 6 goes to 3.

### 4.2 Transfer tables

`α : β` means: α read in this stage appends β, whose letters carry the next stage's index, and the same state, unless
said otherwise.

**Stage 2 -> 3.** Halve the number of counter symbols; notice an odd tape. Read first of each pair: flag unchanged.
Read second: flag is cleared. Ends so that stage 3 reads firsts.

```
H : H -     h : - H -
A : A A     B : B B     C : C C     D : D D
U : U       u : V       X : X X     x : Y Y
V : V       Y : Y Y
```

**Stage 3 -> 4.** Reads every second single U or V, turning it into a live pair and an eliminated pair; the ones in
between vanish. Stage 4 reads seconds exactly if only one live unit was left.

```
H : H h     A : A a     B : B b     C : C c     D : D d
U : U u X x             V : V v Y y             X : X x     Y : Y y
```

**Stage 4 -> 1** (capitals read: more than one candidate). Stage 1 reads firsts.

```
H : H -     A : A a 0   B : B b 0   C : C C     D : D D
U : U U     V : V V     X : X X     Y : Y Y
```

**Stage 1 -> 2.** `A a 0` has odd length, so live tape symbols are read alternately as A and a: every second one is
eliminated. Stage 2 reads firsts after an even number of live tape symbols, seconds after an odd number.

```
H : H h     A : A A     a : C C     B : B B     b : D D
C : C C     D : D D     U : U u     V : V V     X : X x     Y : Y Y
```

**Stage 4 -> 5** (small letters read: the first tape symbol is isolated). The head jumps onto that symbol; H and the
last live counter unit vanish; eliminated tape symbols and counter units are revived. In `U x` and `V y` the x and y
keep **stage 4**.

```
h : [ ]     u : [ ]     v : [ ]
a : - P -   b : - Q -   c : A -     d : B -
x : U x     y : V y
```

**Stage 5 -> 6.** Stage 6 reads firsts after P, seconds after Q. The stage-4 x, y are not read.

```
P : P -     Q : Q       A : A a     B : B b     U : U u     V : V v
```

**Stage 6 -> 3.** The Turing step. δ(state, symbol read) = (new state, one or two symbols written). Capital rows are
read after P, so they use the new state for reading A; small rows after Q, for reading B. Every V becomes U (flag set
again).

```
P : W H -         Q : W - H -
A : A A           a : A A
B : B B           b : B B
U : U  or  U U    u : U  or  U U        (two exactly if this transition writes two symbols)
V : U             v : U
```

W is the written symbols, `A a` for A and `B b` for B, one or two such pairs. W has stage 6 and the **old** state, so
it is read last in this pass and turns into `A A` / `B B` like the rest, at the end of the tape. H and everything
appended after it have stage 3 and the new state.

### 4.3 Why it works

- **Tape halving.** Stage 1 leaves every second live tape symbol, keeping the first. With L symbols, after i passes
  ceil(L/2^i) are live.
- **Counter halving.** Stage 2 gives each live unit an odd appendant (`U` or `V`) and each eliminated one an even
  appendant (`X X`, `Y Y`), so stage 3 reads every second live unit. It makes `U u X x` out of it: the number of pairs
  stays n and the live ones halve.
- **End test.** n is a power of two, so the live count is even until it is 1. Then stage 2 appends one odd-length
  live symbol, so stage 3's input has odd length (all its other appendants are even) and stage 4 reads seconds, the
  small letters. That happens after log n halvings of the tape, and since L <= n exactly one tape symbol, the first, is
  then live.
- **Extra pair.** In that last stage 3 the counter has 2n-1 symbols and yields n+1 pairs; the live pair vanishes in
  stage 4, leaving n.
- **Flag.** ceil(L/2^i) is even at each of the log n halvings exactly when L = n. Otherwise some stage 2 reads
  seconds and turns U into V and X into Y. So at stage 6 the letters are U exactly when the tape is full, and then a
  step writing two symbols doubles the counter. L <= n is kept.
- **Jumping the counter.** After the lower-case stage 4, each eliminated counter pair has become `U5 x4`. If the
  counter lies after the isolated symbol, stage 5 reads P or Q before reaching it, on the half that skips x4. If it
  lies before, its `U5 x4` come ahead of P: they are read on the half that sees x4, stage 4 processes each x4 again
  (again `U x`), and the counter is moved behind P, where x4 is skipped. Either way the counter learns it is in
  stage 5 by having its first symbols read.
- **Rotation.** Stage 6 starts at P or Q, so the appended tape begins just after the old head position and the written
  symbols come last: the next head symbol is in front.
- **Direct entry to 3.** Stage 6 reads one symbol of each counter pair and appends single `U`s, the form stage 2
  leaves, so stage 3 gets its expected input: n pairs again (2n if doubled).

Cost per Turing step: O(log n) passes over O(n) symbols, with n below twice the tape length or the initial n,
whichever is larger. So tag systems simulate Turing machines in polynomial time, and therefore so do the small universal machines
that work by simulating tag systems, those of section 3 among them. Halting is not treated by these tables.

### 4.4 Trace

Tape A B A, head on the first A, n = 4, counter after the first A. Both steps write two symbols for A, one for B:
step 1 reads A, writes B B; step 2 reads B, writes A. Indices omitted. Each line is a word built by one pass; its
first symbol may already be deleted, unread, when the next pass starts reading (`(read h)`, or a leading `-`).

```
2    H h A A U u U u U u U u B B A A
3    H - A A U U U U B B A A
4    H h A a U u X x U u X x B b A a
1    H - A a 0 U U X X U U X X B b 0 A a 0
2    H h A A U u X x U u X x D D A A                (read h: flag cleared)
3    - H - A A V Y Y V Y Y D D A A
4    H h A a V v Y y Y y Y y D d A a
1    H - A a 0 V V Y Y Y Y Y Y D D A a 0
2    H h A A V V Y Y Y Y Y Y D D C C
3    H - A A V Y Y Y Y Y Y D D C C
4    H h A a V v Y y Y y Y y Y y D d C c            (read h: isolated)
5    - P - V y V y V y V y B - A -
6    P - V v V v V v V v B b A a

3    H - U U U U B B A A B B B B                    (tape B A B B)
4    H h U u X x U u X x B b A a B b B b
1    H - U U X X U U X X B b 0 A a 0 B b 0 B b 0
2    H h U u X x U u X x B B C C B B D D
3    H - U X X U X X B B C C B B D D
4    H h U u X x X x X x B b C c B b D d
1    H - U U X X X X X X B b 0 C C B b 0 D D
2    H h U u X x X x X x B B C C D D D D
3    H - U X X X X X X B B C C D D D D
4    H h U u X x X x X x X x B b C c D d D d        (read h)
4.5  U x U x U x U x - Q - A - B - B -              (read x)
5    - Q - A - B - B - U x U x U x U x
6    Q A a B b B b U u U u U u U u
```

In step 1 the counter follows the isolated symbol, so stage 5 reads P at once; in step 2 it precedes it, hence the
line 4.5. In step 1 the tape (3) is shorter than n = 4, so the flag is cleared and nothing doubles. In step 2 the tape
has length 4 = n and the flag stays set; only one symbol is written, so again nothing doubles.

## 5. Variations on the ossification reaction

Besides `A4 up 5 Ebar` (07), two other reactions of an A4 with an Ebar give a C2.

| Reaction | Verdict |
|---|---|
| `up 1` | unusable: the `over` distance from the new C2 to the Ebar is 1, not 0, so ossification fails |
| `up 2` | ossifies, but leaders and primary components would need other internal arrangements, and then the construction fails |

Why `up 2` fails, **asserted**: whatever the arrangements, the condition for the invisible left by a rejection,

```
4 + 1 + (2c-1)*5 + 2 + 5 + 5 = 0   (mod 6)
```

whose terms come from nearly every part of the construction (07), would be odd on one side and even on the other, so
no c satisfies it, whatever is required of appendant lengths. The line above is the `up 5` form (left side 10c+12,
solved by 3 | c); which terms `up 2` changes is not given, so the claim is **open**.

The spacings, including those inside leaders and components, leave much freedom; the ones used (06) are a compact
choice. If acceptor and rejector could be produced `up 2` from where the leader now produces them, primary components
and short leaders could be dropped; this is an unsolved simplification.
