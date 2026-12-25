# Collisions

Every collision the construction uses, as panels (a) to (z) with all their distances, and what the clusters that collide are made of. It relies on 02 for the gliders, `up`, `over` and how they are measured, and on 06 for the blocks; why the collisions happen in the right order and for ever is 08.

## Ground rules

- A collision, between single gliders or between clusters (which act like very large gliders), is completely determined by the spacings between its parts.
- Every cluster-level collision has Ē material on the right (leaders, table data, invisibles, moving data) and on the left either C2 material (tape data) or A material (ossifiers, acceptors, rejectors). The halting collision (z) is the one exception: ossifiers meet tape data.
- C2 material against Ē material: the outcome depends only on `over` mod 4. A material against Ē material: only on `up` mod 6. The moduli come from the periodicity of Ē.
- The spacing at a collision follows from the spacings of the earlier collisions that border the ether region above it. If every such region leads to the proper collision, induction gives all collisions.
- Crossing collisions do not change relative spacings. So when gliders in a collision have come through crossings, their distance is taken where they were created, before the crossings. Only collisions with acceptors and rejectors are never preceded by crossings.
- A distance to or from a cluster is taken to or from its nearest glider, the one touching the ether in which the measurement is made.

**Reading the panels.** Time runs downward. "In" lists what enters at the top, "Out" what leaves at the bottom, both left to right. `X → Y over 3` means "from X to Y is over 3". All `up` values are mod 6, all `over` values mod 4. Ē, C2 and A lines move left, not at all, and right. A measurement line may be continued across a glider or cluster; the two sides of that glider are different patches of ether, and the measurements below say which side each end is on. "Incoming" and "outgoing" are relative to the collision named.

## Words for clusters

| Short | Cluster | Short | Cluster |
|---|---|---|---|
| td | a character of tape data | pri | primary component (first of an appendant) |
| md | moving data | std | standard component |
| inv | invisibles | raw | raw leader |
| acc | acceptor | prep | prepared leader |
| rej | rejector | short prep | prepared short leader |

In the panels with clusters, a meeting point of two cluster lines stands for all the single collisions between their gliders. The kinds of meeting are: prep × td (the reading), short prep × td, td × inv/md (crossing), acc/rej × component, acc/rej × raw leader (absorption).

## Collision table

| Collision | Class needed | Outcome | Panel |
|---|---|---|---|
| C2 and Ē | C2 → Ē over 3 | they cross | a-d |
| A4 and Ē | A4 → Ē up 5 | a C2 (ossification), over 0 from that Ē | e, g, h |
| A4 and Ē | A4 → Ē up 0 | they cross | f, g, h |
| td and md or inv | every C2-Ē pair over 3 | they cross | d, s, t, u |
| prep and td | td → prep over 1 | two invisibles, and acc if the character is Y, rej if it is N | m, v |
| short prep and td | td → short prep over 1 (afterwards inv → short prep is over 2) | invisibles, and a rej for Y and N alike (absorbed at once by the raw leader) | r, w |
| acc and pri/std | component → acc up 3 | component becomes md; acc goes on | i, k |
| rej and pri/std | component → rej up 0 | component deleted; rej goes on | j, l |
| acc and raw | std → acc up 3, acc → raw up 3 | acc absorbed, raw becomes prep | p, n, x |
| rej and raw | std → rej up 0, rej → raw up 0 | rej absorbed, raw becomes prep | q, o, r, y |
| ossifiers and td | halting only | C2, F, C2, C2 | z |

For the first collision after a prepared leader (i, j), the leader stands where the previous component stands: prep → acc up 3, prep → rej up 0.

## What the clusters are made of

| Cluster | Gliders, left to right | Spacings |
|---|---|---|
| ossifier | A4, A4, A4, A4 | `up` 14×6−1, 12×6−1, 13×6−1 (83, 71, 77; each 5 mod 6) |
| td, Y | C2, C2, C2, C2 | `over` 18, 18, 14 |
| td, N | C2, C2, C2, C2 | `over` 18, 10, 14 |
| md, one character | Ē, Ē, Ē, Ē | each step `up 4, over 3` as classes; the middle step of N is 8 `over` longer than that of Y |
| inv, from one reading | Ē, Ē | second is `up 1` from the first as a class, so that both cross an A4 (g); the exact gap records acceptance or rejection |
| acc | A, A, A | `up 4`, then `up 1` |
| rej | A^3 | closely packed: `A ^-1 A ^-1 A` |
| prep (block G) | Ē, E, E4, Ē, Ē, Ē, Ē, Ē | see 06 |
| raw (block K) | E5, E2, E4, Ē, Ē, Ē, Ē, Ē | see 06 |
| raw short (block L) | E5, E2, E4, Ē, Ē, Ē | see 06 |
| short prep (no block) | made from L by the change that turns K into G; Ē, E, E4, Ē, Ē, Ē (a rej meeting L's gliders gives these) | see 06 |
| pri (block H) | six Ē | see 06 |
| std (blocks I, J) | six Ē | see 06; J is I with a longer first step |

- The last Ē of a cluster block's left neighbour is not part of the cluster; it fixes the cluster's position (06).
- A character of table data is two components: Y = II, N = IJ (the first one of an appendant is pri in place of std). An acceptor turns each component into two Ē, so two components give one md character.
- md is coded the other way round from td: a wide middle step in md (N) gives a narrow middle gap in td.
- All td gaps are 2 mod 4, as (c) requires.
- Acceptor and rejector are both three A: single and spread out in an acceptor, packed together in a rejector.

## What happens inside the clusters

- **How spacing carries the data.** Two Ē that are both ossified must be `up 4, over 3` as classes; the slack is free, and
  that is the data. Each `over 4` more between the two Ē puts the two C2 they become 4 columns closer. So the middle step
  of md N, 8 wider than in Y, gives the td gap 10 instead of 18. Ossification can only leave gaps `C2 ^(4k+2) C2`, from 10
  up to a maximum set by the spacing of the A4s. All data differ only in slack, so every value crosses every other in the
  same way.
- **How close.** Two C2 must be at least `C2 ^6 C2` apart, or their crossings run into each other (**asserted**). The smallest
  gap used is 10. Two Ē need no minimum for crossing a C2: any ether between them is enough. The last Ē of md must not be
  very close to the inv that follows it (**asserted**, no bound given).
- **The reading.** The first Ē of the prep meets the four C2 in turn, sends out two A on the way and leaves as an inv. The middle
  gap of Y or N decides when the second A arrives, and the other Ē of the prep shape the result: three separate A for Y,
  A^3 for N. Both have width 3*6 = 4 mod 14; that is forced, since widths add and the incoming gliders are the same kinds.
- **History.** The gap inside each pair of inv records accept or reject, so the inv are a complete record of the run.
- **A component** becomes two Ē under an acceptor and nothing under a rejector; the acc or rej goes on unchanged until the next
  raw leader absorbs it.

These inner steps are described, not derived: the insides of leaders and components are taken as given. Each is a finite
run of Rule 110.

## (a)-(d): an Ē crossing a C2

Measured in vertical columns of ether triangles; every fourth column is marked to carry a column across a distance.

### (a) The crossing

In: C2, Ē. Out: Ē, C2. There is only one crossing collision between an Ē and a C2.

| From → to | over |
|---|---|
| incoming C2 → incoming Ē | 3 |
| outgoing Ē → incoming C2 | 3 |
| incoming Ē → outgoing C2 | 0 |

Hence outgoing Ē → outgoing C2 = 3 + 3 + 0 = over 2. Also incoming C2 → outgoing C2 = over 3, and each crossing displaces the Ē and the C2 by the same amounts every time.

### (b) Two Ē through one C2

In: C2, Ē1, Ē2. Out: Ē1, Ē2, C2.

- incoming Ē1 → C2 as it leaves Ē1: over 0 (from a).
- that C2 → incoming Ē2: over 3 (the crossing condition).

So two consecutive Ē both cross a C2 **if and only if** Ē1 → Ē2 is over 3. Their spacing afterwards is the same, since each is displaced identically. Used for: moving data through tape data (s, u).

### (c) Two C2 against one Ē

In: C2a, C2b, Ē. Out: Ē, C2a, C2b. The Ē crosses C2b first. A column is taken on the Ē between the two crossings.

- C2a → Ē (between): over 3 (crossing condition for C2a).
- Ē (between) → incoming C2b: over 3 (from a).

So two consecutive C2 both cross an Ē **if and only if** C2a → C2b is over 3+3 = over 2. They are still over 2 apart afterwards, since each is displaced identically. Used for: tape data (t).

### (d) Rows through rows

In: C2, C2, C2, C2, Ē, Ē, Ē, Ē. Labels: each C2 → next C2 over 2 (three times); last C2 → first Ē over 3; each Ē → next Ē over 3 (three times).

The first Ē crosses all four C2. The other collisions among the first three C2 and last three Ē are drawn as `?`. Answer: after the first Ē the C2 are still over 2 apart, so the second Ē crosses them all, and so on: every Ē crosses every C2.

## (e)-(h): an Ē hitting an A4

`up` is measured in diagonal rows of ether triangles; every sixth row is marked to carry a row across a distance.

### (e) Ossification

In: A4, C2, Ē1, Ē2. Out: Ē2, new C2, old C2. Ē1 crosses the old C2 and then hits the A4; Ē2 crosses both C2.

| From → to | Value |
|---|---|
| A4 → Ē1 | up 5 |
| Ē1 → Ē2, both before crossing the old C2 | over 3 |
| old C2 (after Ē1) → Ē2 | over 3 |
| Ē1 → Ē2, both after crossing the old C2 | over 3 |
| new C2 → Ē2 (after it has crossed the old C2) | over 3 |

Three collisions of an Ē with an A4 give a C2; only `up 5` is usable. The new C2 is over 0 from the Ē1 that made it. Consequence of the labels: new C2 → old C2 (as the Ē2 finds them) is over 2, so the next Ē crosses both.

The other two: at `up 1` new C2 → Ē is over 1 instead of 0, so (e) as a whole fails. At `up 2` that problem is absent, but leaders and primary components would need other internal arrangements (09).

### (f) Crossing an A4

In: A4a, A4b, Ē. Out: Ē, A4a, A4b.

| From → to | up |
|---|---|
| A4a → Ē (after it has crossed A4b) | 0 |
| Ē (after it has crossed A4b) → incoming A4b | 5 |

An Ē crosses an A4 **if and only if** A4 → Ē is up 0. The crossing visibly displaces the A4; this does not matter and is not drawn. The incoming A4 is up 5 from the outgoing Ē, so two consecutive A4 both cross an Ē only if they are up 0 + 5 = up 5 apart. The construction always spaces A4s so.

So every Ē either passes all A4s (an **invisible**) or is converted into a C2 (tape data) by the first A4 (ossifier) it hits (**moving data**).

### (g) What follows an invisible

In: A4, Ē1, Ē2. Out: Ē1; A4 and Ē2 meet at `?`. Ē1 crosses the A4.

| From → to | up |
|---|---|
| outgoing A4 → incoming Ē1 | 5 |
| Ē1 → Ē2 | k |

k = 0: Ē2 is converted to a C2 (moving data). k = 1: Ē2 crosses (another invisible). Reason: A4 → Ē2 = 5 + k, which must be 5 or 0.

### (h) What follows moving data

In: A4a, A4b, Ē1, Ē2. Out: C2; A4a and Ē2 meet at `?`. Ē1 is converted by A4b into the C2; Ē2 crosses that C2 and reaches A4a.

| From → to | Value |
|---|---|
| A4a → A4b | up 5 |
| A4b (its row continued across the new C2) → Ē1 | up 4 |
| Ē1 → Ē2 | up k, over 3 |
| Ē2 before crossing the C2 (row continued across) → Ē2 after | up 4 |

k = 4: Ē2 is converted (more moving data). k = 5: Ē2 crosses (an invisible). Reason: A4a → outgoing Ē2 = 5 + 4 + k + 4 = k + 1 mod 6, which must be 5 or 0.

(g) and (h) together:

| Previous Ē | Next is moving data | Next is invisible |
|---|---|---|
| invisible | up 0 | up 1 |
| moving data | up 4 | up 5 |

## (i)-(l): acceptor or rejector on table data

A prep hitting td produces a pair of invisibles (leftward) and an acc or rej (rightward). The acc or rej then runs through the components: an acceptor converts each into md, a rejector deletes each; both go on. All values are `up`.

### (i) Y read, then the primary component

In: td, prep, pri. Out: inv, md, acc.

| From → to | up |
|---|---|
| prep → acc (above the acc × pri meeting) | 3 |
| acc → pri | 5 |
| inv → acc (below) | 0 |
| acc → md | 0 |

### (j) N read, then the primary component

In: td, prep, pri. Out: inv, rej. prep → rej: 0. rej → pri: 2.

### (k) Acceptor on a later component

In: acc, pri/std, std. Out: md, md, acc. The first component is pri or std, the second std.

| From → to | up |
|---|---|
| first component → acc | 3 |
| acc → second component | 5 |
| first md → acc | 0 |
| acc → second md | 4 |

### (l) Rejector on a later component

In: rej, pri/std, std. Out: rej. first component → rej: 0. rej → second: 2.

Consequences. Component to component is up 2 whichever way it is read (3 + 5 = 8 = 2, and 0 + 2 = 2), and so is prep to pri, so one arrangement of table data serves both cases. The md comes out inv → md = up 0 + 0 = 0 and md → md = up 0 + 4 = 4, which are the "moving data" entries of the table after (h).

## (m)-(o): the invisibles get the right `up` alignment

### (m) The reading, with what came before

In: td, inv/md, prep. Out: inv/md, inv, acc/rej. The preceding inv/md crosses the td; then the prep hits it. The preceding inv or md was made as in (n) or (o).

| From → to | up |
|---|---|
| incoming inv/md → prep | k |
| outgoing inv/md → incoming inv/md (across the td) | 2 |
| incoming prep → outgoing inv (across the td) | 3 |

So outgoing inv/md → new inv = 2 + k + 3 = k + 5: the alignment of the new invisibles is fixed by that of the prepared leader.

### (n) After moving data: the leader was prepared by an acceptor

In: acc, std, raw. Out: md, prep.

| From → to | up |
|---|---|
| md → acc | 0 |
| acc → prep | 0 |
| md → prep | k, here k = 0 |

The invisibles get alignment 5: an invisible after moving data (h).

### (o) After invisibles: the leader was prepared by a rejector

In: td, prep, pri, std, raw, and the rej produced at the top. Out: inv, prep. c is the number of characters of table data rejected, so 2c components: one pri and 2c−1 std.

| Step, read below the rejector | up |
|---|---|
| inv → rej, before it meets the pri | 4 |
| rej before the pri → rej after it | 1 |
| rej before a std → rej after it (drawn once, braced "2c−1") | 5 each |
| rej → prep, after the last component | 2 |
| inv → prep | k, here k = 2 |

The rejector's own steps (1 across pri, 5 across each std) compare it with itself before and after, on its lower left.
That side of its path is one patch of ether, so nothing has to be carried through the component.

k = 4 + 1 + (2c−1)·5 + 2 = 10c + 2. Because c is a multiple of 6 (a multiple of 3 is what is needed here), k = 2. The invisibles get alignment 2 + 5 = 1: an invisible after an invisible (g). For c = 0 the previous leader was a short leader and this panel does not apply; (r) gives k = 2 as well.

## (p)-(r): placing raw leaders

A raw leader is placed up 0 from the previous component.

### (p) Prepared by an acceptor

In: acc, std, raw. Out: md, prep. std → acc: up 3. acc → raw: up 3. (3 + 3 = 0.)

### (q) Prepared by a rejector

In: rej, std, raw. Out: prep. std → rej: up 0. rej → raw: up 0.

So the same placement, up 0, suits both.

### (r) No components: after a short leader

In: td, short prep, raw. Out: inv, prep.

| From → to | up |
|---|---|
| short prep → rej | 0 |
| rej → raw | 0 |
| inv → rej | 0 |
| rej → prep | 2 |
| inv → prep | k, here k = 2 |

With no previous component the raw leader is placed up 0 from the previous short leader, whose lower right gliders the preparation does not touch. Raw leaders after short leaders therefore become prepared leaders with k = 2, the c = 0 case of (o).

Raw **short** leaders, because their first Ē sits differently, are always placed up 3 higher, measured through the E^n, than the regular raw leaders of (p)-(r).

**Asserted:** a short leader begins exactly as a regular one does, so its prepared form stands to the absorbed acc/rej, and to its first invisible, as a regular prepared leader does; the calculations for that invisible apply to it.

## (s)-(u): md and invisibles get the right `over` alignment to cross tape data

All values are `over`. Each collision-made Ē must be over 3 from the Ē before it (b), and over 3 after the C2 before it (a, c).

### (s) First moving data after an invisible

In: td, prep, pri. Out: inv, md, acc.

| From → to | over |
|---|---|
| inv → prep | 1 |
| prep → pri | 0 |
| pri → md (across the acc) | 2 |

In pri → md the ends are the first Ē of the component and the first Ē of the pair made from it; this holds of every
component, pri or std.

inv → md = 1 + 0 + 2 = over 3, as (b) requires. The upper collision is also that of (t), the lower one the upper of (u).

### (t) Invisibles

In: td1, td2, prep. Out: inv, td1, acc/rej. The invisible made from td2 then crosses td1.

| From → to | over |
|---|---|
| td1 → td2 | 2 |
| td2 → inv | 1 |

td1 → inv = over 3, so an invisible always crosses the tape data (a, c). Holds whether an acc or a rej is produced.

### (u) Moving data after moving data

In: acc, pri/std, std. Out: md, md, acc.

| From → to | over |
|---|---|
| first md → first component | 1 |
| first component → std | 0 |
| std → second md (across the acc) | 2 |

The ends are: in md → component, the last Ē of the first pair and the last Ē of its component; in component → std, the
last Ē of the one and the first Ē of the other; in std → md, the first Ē of std and the first Ē of its pair. Each
reading takes the same column, left or right, at both ends.

md → md = over 3 (b). It applies to every later component in turn: the lower collision becomes the upper one of the next instance.

## (v)-(y): the prepared leader gets the right `over` alignment to read

All values are `over`.

### (v) The reading position

In: td, Ē, prep. Out: Ē, inv, acc/rej. The Ē (last of the md or inv before the leader) crosses the td; then the prep hits it.

| From → to | over |
|---|---|
| incoming Ē → td (after that crossing) | 0 (the crossing, a) |
| td → prep | 1 |

So the preparation must leave: previous incoming Ē → prep = over 1. (w), (x), (y) show each way of preparing does.

### (w) After a short leader

In: td, short prep, raw. Out: inv, prep. inv → short prep: 2. short prep → prep: 3. Total 5 = 1.

In (s), (w) and (y) the column continued from an incoming leader is the one on its right side, at its last Ē. So inv → leader is 1 for a regular prep but 2 for a short one, which has two Ē fewer.

### (x) After an accepted appendant

In: acc, std, raw. Out: md, prep. md → std: 1. std → raw leader as it becomes prep: 0. Total 1.

The second reading is from the right side of the component's last Ē to the left side of the prepared leader's first Ē.

### (y) After a rejected appendant

In: td, prep, pri, std, raw, and the rej. Out: inv, prep. Successive steps:

| From → to | over |
|---|---|
| inv → prep (the old leader) | 1 |
| old leader → pri | 0 |
| across the rej × pri meeting | 3 |
| to the std | 0 |
| across the rej × std meeting | 3 |
| to the new prep | 0 |

The pair "0, 3" (component, then across it) is braced "2c−1": once per std. Total 1 + 0 + 3 + (2c−1)(0 + 3) + 0 = 6c + 1, which is 1 mod 4 because c is a multiple of 6 (even is what is needed here).

(o) needs c divisible by 3 and (y) needs c even: hence appendant lengths that are multiples of 6.

## (z): halting

In: A4, A4, A4, A4 (ossifiers, one behind the other), then C2, C2, C2, C2 (one character of td). Out: C2, F, C2, C2. No distances are labelled.

| Step | Meeting | Result |
|---|---|---|
| 1 | first A4 and first (leftmost) C2 | an Ē going left, and an A going right |
| 2 | that A and the second C2 | C2 becomes C1 |
| 3 | second A4 and the Ē of step 1 | a C2 |
| 4 | third A4 and that C2 | an Ē going left, and an A going right |
| 5 | that A and the C1 | F |
| 6 | fourth A4 and the Ē of step 4 | a C2 |

Each A4 acts on the leftmost glider that is left: on a C2 it leaves an Ē and sends an A into the neighbour (C2 becomes C1, C1
becomes F); on an Ē it leaves a C2. So the row goes `C2 C2 C2 C2`, `Ē C1 C2 C2`, `C2 C1 C2 C2`, `Ē F C2 C2`, `C2 F C2 C2`. An A4 and a
C2 can meet in only one way (02), so those steps need no class. The first A4 and the leftmost C2 meet before any other pair.

**The signal.** The shortest patterns that occur for the first time in this collision:

- in a row (14 neighbouring cells, left to right): `01101001101000`
- in one cell over time (15 steps): `110101010111111`

The first is the pattern the theorem uses. That neither occurs anywhere else in the run is **asserted** here (08).

The third and fourth C2 are untouched. The F moves left and later runs into the C2 of step 6; the patterns have appeared by then. An F is produced if and only if the Turing machine halts: the tag system is built so that after halting no more appendants are added to the tape, which makes ossifiers eventually hit a character of tape data.

If instead the whole tape is rejected before the next ossifier arrives, the ossifier meets a prepared leader rather than tape data; that is not the collision (z). A compiled Turing machine avoids this while running (05, 08).
