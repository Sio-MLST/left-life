# Why it works

The proof that the initial row of 05 carries out the cyclic tag system of 04, as an induction over its steps, and the list of everything still missing. It relies on 02 (distances, the class of a pair), 03 and 04 (the tape while running and at the halt), 05 (the row, `v`), 06 (spacings in the blocks) and 07 (the panels, cited by letter). `up` is mod 6 and `over` mod 4 unless called exact. Numbers in brackets refer to the gaps at the end.

Nothing here rests on test runs. A statement is argued, or it is a gap to be proved.

## The argument

The outcome of a collision depends only on the spacing at which its parts arrive, and that spacing only on a class: `up` mod 6 or `over` mod 4. The spacing follows from the spacings of the earlier collisions that border the ether region above it. So if every such region leads to the proper collision, then by induction all collisions are proper. The panels of 07 go through the regions.

The induction is on collisions in the order of their causes. What it assumes is that the earlier ones were proper; what it concludes is the next spacing, and with it the next collision. Below, the same induction is arranged by the steps of the cyclic tag system, which is one such order and lets the tape be named. What still has to be said is: that proper collisions add up to the actual run, that they come in the assumed order and have room, and the inequality behind `v`.

## Three separate questions

For each kind of collision:

1. **What happens in the right class.** A finite run. The rule commutes with shifts, and an ether period leaves the ether as it is, so the outcome depends only on the class (02). Information moves one cell per step, so a neighbour far enough away does not enter. One proved run per kind settles it at every place and time.
2. **Why the gliders arrive in that class.** A sum of distances. It is a conclusion of the induction; it must never be among its assumptions.
3. **Why that collision comes next.** The sign of a linear expression in exact distances.

For question 1, a cluster's internal spacings belong to the collision. A cluster has slack (gaps larger by whole periods), so a cluster collision is one finite run only after it is cut into meetings with bounded gaps:

- n Ebar against m C2 is a grid of n*m single crossings (d). Every crossing displaces the Ebar by one fixed amount and the C2 by another. When Ebar i meets C2 j, it has crossed the same number of C2s as every other Ebar has at C2 j, and likewise for the C2. So equal spacings stay equal and the order in the grid is kept.
- Ebars against A4s is the same kind of grid as long as they cross; an ossification removes one line of each kind.
- An acceptor or rejector meets components one at a time.
- The reading, the preparation, and an acceptor or rejector on a component are single finite runs, one for each value of the slack that occurs [3].

## The size of the numbers does not matter

The tape is unary and exponentially long (03). The proof never evaluates it: the tape is an arbitrary word, the step lemma is about one symbol of it, and the induction is on the number of steps. Only the finitely many runs of question 1 are executed, each a few hundred cells and rows.

## The form of the induction

**No single row describes "after n steps".** The components of step n reach the acceptor while the moving data of earlier steps are still on their way to the ossifiers, and the invisibles of every earlier step are still travelling left. How many steps overlap has no bound.

**Time is therefore cut into regions, not rows.** Region n is the part of space-time that belongs to step n. Its lower border `b_n` is built from `e_n`, the last Ebar that step n sends left:

- to the right, `b_n` runs from the birth of `e_n` below the acceptor or rejector and below the patch where it prepares the next leader, crosses that leader (now prepared), and goes up to the initial row between it and the table data behind it;
- to the left, it follows `e_n` through all its crossings;
- if `e_n` is an invisible, that goes on for ever; if it is moving data, it ends in an ossifier's A4, and `b_n` goes on as an Ebar crossing the ossifiers not yet used would, so that later Ebars do not catch it up.

Region 0 lies between the initial row and `b_0`, where `e_0` is the last Ebar of the initial tape; there the leader is prepared from the start. Region n lies between `b_(n-1)` and `b_n`. The crossings and the ossification of `e_n` itself belong to region n. A short leader has no table data behind it; `b_n` then goes up between it and the next raw leader.

**A cut that suits a formal proof.** Make the pieces smaller than regions, and finite:

1. **The borders of the pieces are one column per row.** The pieces are numbered p = 0, 1, 2, ... from left to right. The border on the right of piece p is a function `k_p(t)` with `|k_p(t+1) - k_p(t)| <= 1`, `k_(p-1)(t) <= k_p(t)`, and for each t `k_p(t) → ∞` as p grows. Piece p is the cells with `k_(p-1)(t) <= x <= k_p(t) + 1`; piece 0 has no left end. So neighbouring pieces share a strip two cells wide, and a piece may be no more than that strip in some rows. A region is made of several pieces. `b_n` itself is not such a border: after the birth of `e_n` one row meets it three times, at `e_n`, under the acceptor or rejector, and at the leader. The acceptor or rejector crosses borders of pieces on its way right.
2. **Gluing theorem, the centre of the proof.** Give each piece a filling. If (i) in every filling each cell whose three parents lie in the piece obeys the rule, (ii) neighbouring fillings agree on their shared strip, and (iii) row 0 is the initial row, then the fillings together are the run.
3. Inside a piece the filling is put together from **tiles**: finite patches, each checked once by machine. The kinds are free flight of one glider by one period, one crossing, one ossification, one reading, one component under an acceptor or rejector, one preparation. The step lemma is an induction on the number of C2s, components and A4s, and speaks only of gliders, exact gaps and classes.
4. **Only finitely many A4s.** For a statement about times up to T, keep the N ossifiers nearest the tape, with N large for T, and put ether to their left. Within T the change cannot reach the cells in question.

**Why the gluing theorem is true.** Take a cell x in row t+1. Let p be the least number with `x + 1 <= k_p(t) + 1`. Then the parents x-1, x, x+1 lie in piece p: the right end by choice, and on the left p being least gives `x + 1 >= k_(p-1)(t) + 2`, so `x - 1 >= k_(p-1)(t)`. Since borders move at most one column per row, x itself lies in piece p in row t+1. So by (i) the cell obeys the rule in filling p, and by (ii) it does not matter which filling a shared cell is read from. Row 0 is right by (iii), and a run is determined by row 0 and the rule. Induction on t.

What it does not give: the fillings. That the pieces of a region can be filled is the step lemma, and that is where the work is. The shared strip is not initial data, since information enters across it; so a piece is not computed from its border, it is specified and checked.

**n Ebars through m C2s**, the pattern for every such induction. The border between Ebar i and Ebar i+1 passes C2s that have been displaced i times. Every Ebar displaces every C2 by the same vector and the other way round, so all gaps, exact ones too, are the same on every border, and the class at crossing (i, j) follows from the first one. It closes for all n and m, provided single crossings leave room for each other [5]; if they do not, the tile is a larger group.

## The state on a border

`S_n` is the list of everything that crosses `b_n`, that is, everything still to be used.

| Part | Content | Distances |
|---|---|---|
| ossifiers | the A4s not yet used, unending to the left, in fours (the first may be partly used between components) | exact `up` 83, 71, 77 within a four, `5 + 6v` between fours; all up 5 |
| tape data | the C2s of the present tape, first symbol rightmost, last appended leftmost | gaps 18,18,14 (`Y`) or 18,10,14 (`N`); every C2 to the next over 2, between characters too |
| `e_n` against the ossifiers | the next A4 → `e_n` (invisible), or the A4 that takes `e_n` → `e_n` (moving data) | up 0 (invisible, it crosses); up 5 (moving data) |
| `e_n` against the tape | each C2 → `e_n` before crossing; but the C2 that `e_n` itself became, if it is moving data | over 3; over 0 for that one C2 (e) |
| next leader, prepared | `e_n` → leader | over 1, regular or short; up k with k = 0 if `e_n` is moving data, 2 if invisible |
| table data | the list from entry n+1 on, all Ebar material | exact, as in the blocks (06) |
| slack | how long the next ossifier still needs, see "The number v" | exact, in rows |

Everything is a class except the gaps that carry data, the distances in the table, and the slack. Invisibles and moving data of earlier steps are not in the state: they lie above `b_n`, finished.

The classes determine every outcome in region n+1, but not its room: for [5] the state must also bound from below the exact distances from `e_n` to the leader and between neighbouring C2s. The first is fixed by the case (accepted, rejected). The second takes the values in the table inside a character. Between the last character of one appended word and the first of the next it depends on how many entries were rejected in between; that it is large enough is the same condition as the slack being positive, with a margin.

**The state says nothing about the future.** The table describes; the definition is this. `State(P; w, j, a)`: w is the tape word, j the number of the step (list position `j mod s*|Phi|`), a the number of the last step that appended (-1 at the start), and P a list of **exact places** (line and phase) for the gliders in the table. "Accepted" below means `a = j-1`. The conditions on P are:

- exact, by design: the A4s relative to the next unused one, the list from entry j on relative to the leader, the C2 gaps inside each character as w spells them [1];
- classes, which are now facts about P: C2 to C2 across characters over 2; C2 to `e` over 3, except the C2 that `e` became, which is over 0; A4 to `e` up 5 if accepted, else 0; `e` to leader over 1, and up 0 if accepted, else 2;
- lower bounds: gaps between characters, and `e` to leader, leave the room a meeting needs [5].

The slack of P is a number computed from these places ("The number v"). The border and its two-cell strip are computed from P by arithmetic too. That a glider "will cross" or "will be ossified", or that the slack "stays" positive, may never stand in the state or among the hypotheses. It is a conclusion.

**While the machine runs** there is one bound more. Every pass through the list appends, at one of its first `|Phi|` positions (04). So the next append comes at a step in `Q`: the steps from j up to position `|Phi|-1` of the pass after the one that holds step a (at the start, of the first pass). With `c_i = h_i + K`, the most that step i can take from the slack,

```
slack >= margin + sum of c_i over i in Q                    (R)
```

It is the sum for those particular entries. A count of entries times the largest `c_i` would be far more than one ossifier spacing gives, since entries differ greatly in height.

**Step lemma.** Given `State(P; w, j, a)`, w not empty and `slack >= margin + c_j`: there are P' and fillings of the pieces between the border of P and that of P', which obey the rule, agree on their strips, contain no signal, and `State(P'; w', j+1, a')` holds for the next step of the cyclic tag system. If nothing is appended, `slack'` is `slack - h_j` up to K, so at least `slack - c_j`; if something is, `slack'` is V up to a bounded amount g.

The lemma does not ask that an append is coming, so it serves after the halt too. While the machine runs, (R) gives its hypothesis, since j is in Q, and (R) is carried on ("The number v").

**Inside a step.** It is put together from smaller pieces: the reading, one component under the acceptor or rejector, the preparation, each followed by carrying the Ebar it sent left through the C2s to the ossifiers. For an Ebar on its way left the state is only the ossifiers, the list of C2 gaps and that Ebar; leader, table and any acceptor lie behind the border. The first to prove is one Ebar passing any number of C2s: if borders, strips and composition fit there, the rest has the same form.

**Between two components** the acceptor or rejector is in flight and the appendant partly used up. The state then holds:

- the ossifiers, the tape and e, the last Ebar sent left, with the classes above between these three. A component is half a character, so after an odd number of them under an acceptor the newest character has two C2s and the front ossifier two A4s left;
- the acceptor (three A, up 4 then up 1) or the rejector (A^3), with the same shape as when it was made (07) [1];
- the components not yet met and the raw leader behind them, at their exact places in the list;
- the slack, and r, the number of components already met.

| | acceptor | rejector |
|---|---|---|
| acc or rej → next component, up | 5 (i), (k) | 2 (j), (l) |
| e → next component, over | 1 (s), (u) | 1 + 3r (y) |
| e → acc or rej, up | 0 (i), (k) | 4 if r = 0, else 5r (o) |

e is a new Ebar after each component of an acceptor, so its readings repeat. A rejector sends nothing left, so e stays the second invisible and the readings add up: at `r = 2c` they are the sums in "What is created: the next leader". A rejected appendant is thus an induction on its components inside one region, the border's left part not moving. The acceptor or rejector crosses a border on its way right.

**From this to the theorem.** The initial row gives the first state [10]. If the machine does not halt, (R) holds for ever, so the step lemma applies for ever, the gluing theorem makes the fillings the run, and no filling contains the signal. If it halts, nothing more is appended; the step lemma goes on applying until the slack is too small for it, and the halting lemma ("Halting" below) gives the signal. For this the gluing theorem is needed in the form "up to a given time" [6].

The cases are: `Y` or `N` read; this leader regular or short; the next leader regular or short. A short leader treats `Y` as `N`. In each the filling is, from top to bottom along the leader: the reading; the acceptor or rejector through the components; the preparation of the next leader; and to the left the crossings and ossifications of what was sent out.

**Nothing else collides** follows from the lemma: the regions cover the half-plane, and each filling names every collision in its region. Within a region the list is complete because:

- Gliders of one slope never meet. That leaves A against C2, A against Ebar, C2 against Ebar.
- A single acceptor or rejector starts at the tape symbol just read, to the right of all tape data, and moves right. It meets no C2. It ends in the next raw leader.
- An ossifier A4 reaches the tape only if `slack` runs out.
- All remaining meetings are of Ebar material with one of the other two, and are ordered by the sign rule below.

## Base case: S_0

The tape is moving data, so only A and Ebar material is present in the initial row (05).

| Needed | Read off the blocks |
|---|---|
| all A4s up 5 from the next | k blocks A between two blocks B give up `5 + 6k` |
| first Ebar ossified | last A4 → first Ebar is exactly up 17, class 5 (e) |
| every later Ebar of the tape ossified | each step is up 4 (h, k = 4) |
| it crosses the C2s already made | each step is over 3 (b, e) |
| first leader prepared, in the class for "after moving data" | last Ebar of the tape → leader in block G is up 0, over 1 |

The tape and the first appendant are not empty (04), so the first leader is a regular one. The table above gives the classes only; the rest of the first state, and region 0, are [10].

## Arriving in the right class

"New" and "old" Ebar are two consecutive Ebars sent left. One component under an acceptor gives two Ebar, half a character of moving data (07); the panels label each such two `md`. Here they are called a **pair**, and "moving data" means an Ebar that will be ossified. The distances inside a pair are part of the outcome of that meeting [3].

### What is needed at the ossifiers: up

A4 → next A4 is up 5. An Ebar is ossified at up 5 from the A4 it meets, and crosses at up 0.

| Old Ebar | A4 → new Ebar | Ossified (= 5) if | Crosses (= 0) if |
|---|---|---|---|
| crossed the A4 (g) | 5 (outgoing A4 → old, incoming) + k | k = 0 | k = 1 |
| was ossified by the A4 (h) | 5 (next A4 → used A4) + 4 (used A4 → old, taken across the new C2) + k + 4 (new Ebar before → after crossing that C2) = k + 1 | k = 4 | k = 5 |

Here k = up from old to new. For an invisible, crossing one A4 means crossing them all: the next A4 is up 5 from the outgoing Ebar's row, which is the same situation again (f).

### What is needed at the tape: over

Old → new must be over 3 in every case, and the first C2 → first Ebar over 3 (a, b). Then the whole grid crosses (d).

A new C2 fits the tape. For moving data that crosses the old C2 and is ossified, new C2 → next Ebar is 0 (new C2 → the Ebar that made it) + 3 (that Ebar → next) = 3. After the next Ebar has crossed the old C2, that Ebar → old C2 is 3. So new C2 → old C2 is 3 + 3 = 2, which is what (c) needs. The exact gap between the two C2s falls by 4 for each 4 that the gap between the two Ebars grows. This turns the wide `N` step of moving data into the narrow `N` gap of tape data (07).

### What is created: moving data (symbol Y)

| From → to | up | over |
|---|---|---|
| second invisible of this reading → acceptor (i) | 0 | |
| acceptor → first pair (i) | 0 | |
| **invisible → first pair** | **0**, needed 0 | **1 + 0 + 2 = 3** (s): invisible → leader, leader → primary component, component → its pair |
| pair → acceptor (k) | 0 | |
| acceptor → next pair (k) | 4 | |
| **pair → next pair** | **4**, needed 4 | **1 + 0 + 2 = 3** (u): pair → component, component → next, next → its pair |

The acceptor meets every component in the same class: component → acceptor 3 and acceptor → next component 5 (k), so component → component is 3 + 5 = 2. The rejector: 0 + 2 = 2 (l). The blocks place components, and the primary one after its leader, at up 2, over 0. This one placement serves both outcomes.

### What is created: invisibles (either symbol)

- **First invisible, over.** Tape C2 → next C2 over 2 (c), last C2 → invisible over 1 (t): 2 + 1 = 3.
- **First invisible, up.** Outgoing old → incoming old (across the character read) is 2, incoming old → leader is k, leader → new invisible is 3 (m): outgoing old → new is k + 5. Needed: 5 after moving data, 1 after an invisible. So k must be 0 after moving data and 2 after an invisible, as stated in the state.
- **Second invisible**, relative to the first: up 1, over 3. This is part of the outcome of the reading.

### What is created: the next leader

A raw leader is placed up 0 from the component before it, which serves both outcomes: 3 + 3 = 0 after an acceptor (p), 0 + 0 = 0 after a rejector (q). c is the length of the appendant; it has 2c components, one primary and 2c-1 standard.

| Previous step | up from `e` to the new leader (k) | over from `e` to the new leader |
|---|---|---|
| accepted, `e` = last Ebar of the last pair | 0 (pair → acceptor) + 0 (acceptor → leader) = **0** (n) | 1 (pair → component) + 0 (component → leader) = **1** (x) |
| rejected, `e` = second invisible | 4 (invisible → rejector) + 1 (across the primary) + (2c-1)*5 (across each standard) + 2 (rejector → leader) = 10c + 2 (o) | 1 (invisible → old leader) + 0 (→ primary) + 3 (across it) + (2c-1)*(0 + 3) (→ standard, across it) + 0 (→ leader) = 6c + 1 (y) |
| short leader read, `e` = second invisible | 0 (invisible → rejector) + 2 (rejector → leader) = **2** (r) | 2 (invisible → short leader) + 3 (short leader → leader) = **1** (w) |

- `10c + 2` is 2 mod 6 exactly when 3 divides c; `6c + 1` is 1 mod 4 exactly when 2 divides c. So lengths are multiples of 6. For an accepted appendant c does not enter.
- Tape → leader is then over 1, the reading class (v): if `e` crosses the tape, incoming `e` → C2 is 0 (a), plus 1; if `e` is ossified, its C2 is over 0 from it (e), plus 1.

**Short leaders** (empty appendants) are the case c = 0: both sums give the right class, 2 and 1. A short leader makes a rejector for `Y` and `N` alike, so nothing is appended and `e` is an invisible. The first term of (w) is 2 where that of (y) is 1 because the column is continued from the leader's last Ebar, and a short leader has two Ebars fewer. A raw short leader is placed 3 higher, measured through its E^n, because its first Ebar sits differently. It begins with the same gliders as a regular one, so its prepared form stands to what came before as a regular prepared leader does (07); this last is asserted.

## Crossings do not change classes

All classes above are measured where the gliders are created. Between creation and meeting they pass only crossings:

- every Ebar that crosses a given C2 is displaced by the same amount, and so is every C2 that a given Ebar crosses (a);
- the same holds for Ebar and A4 (f);
- two consecutive Ebars both cross exactly the C2s that lie between their place of creation and the ossifiers. The exception is the C2s made by the old one itself, which are accounted for by the term 4 in (h) and by (e).

So each class between neighbours is carried unchanged to the next meeting. Acceptors and rejectors cross nothing. Exact distances do change; that matters only for the order. That displacements are the same every time follows from the exact outcomes of (a) and (f) [3], since each is one patch, shifted.

## The order of meetings

For an Ebar (or E^n) e, an A line a and a C2 line c to its left (02):

```
D = 3 * over(c → e) - 2 * up(a → e)      D < 0: e meets c first.   D > 0: e meets a first.
```

All distances here are exact.

| Where | Condition | Why it holds |
|---|---|---|
| two Ebars at one C2 or one A line | the earlier is the one with smaller `3 over - 2 up` | they are parallel, so it is the same at every line |
| one Ebar at several C2s or A4s | the nearest first | parallel lines |
| ossification: new Ebar must cross the new C2 before it meets the next A4 | `3 dover - 2 dup - 2g < 0`, with (dup, dover) from old to new Ebar and g the up between the two A4s | on the initial tape the widest step within a character has `3 dover - 2 dup` = 109 (06); smallest g is 71; 109 - 142 < 0; between characters the step is smaller. For appended moving data the exact steps come out of the component meetings and are not yet known [5]. Between appendants it is the condition on `v` |
| acceptor or rejector through the table | components in order, then the raw leader | parallel lines, and the blocks have increasing `3 over - 2 up` |
| next leader is prepared before it reaches the tape | `3 (c_1 - c_2) - 2 (up(leader) - up(A)) > 0` | the A line starts in the column `c_1` of the symbol just read; the next symbol is in a column `c_2 < c_1`; the leader comes later, so on a lower diagonal than the A line. Both terms are positive |

In the ossification condition, each extra over 4 between the Ebars adds 12, and each block A between the A4s subtracts 12. So the 11, 12, 13 blocks A inside an ossifier are needed for the order, not only for spacing.

The rule compares undisturbed lines. A meeting takes room, so the difference must exceed a margin, and collisions near each other must not overlap [5].

## The number v: ossifiers meet no tape data

**Rows at a fixed column.** An exact step (up, over) between two Ebar lines is `10.5 over - 7 up` rows, between two A4s `7 up` rows. The heights of the blocks are H 780.5, I 794.5, J 878.5, K 1267.5, L 886; one block A is 42, one ossifier unit `V = 42v + 1652`. `H_list` is the height of one pass of the list.

**Slack.** Let x be the column of the leftmost C2 of the tape, and

```
slack = (row in which the next ossifier would reach x) - (row in which the next leader passes x)
```

The k-th ossifier meets the k-th character of moving data, and no tape data, if the slack is positive, with the margin of [5], whenever a character of moving data passes x. Inside an appended word that is the ossification condition above. From one step to the next:

- `h_i` is the exact number of rows, at a fixed column, from leader i to leader i+1: the height of entry i of the list, its leader and table data. It is fixed by the blocks [1]. The heights above are averages; the differences do not add up over entries and go into g;
- each entry read also sends two invisibles through that C2 and that ossifier, which changes the slack by a fixed amount, in one direction or the other. Call a bound on it K [4]. So a step that appends nothing takes at most `c_i = h_i + K`;
- when the last Ebar of a word is ossified, its C2 is the leftmost and the next ossifier is V behind the one just used; the next leader is a fixed distance behind that Ebar. So the slack is V up to a bounded amount g, whatever it was before.

**Why twice the height.** (R) is carried over a step that appends nothing, since Q loses step j and the slack at most `c_j`. After an append at position p of its pass, Q runs from position p+1 to position `|Phi|-1` of the next pass: fewer than `(s+1)*|Phi|` entries, and two whole passes with the first p+1 entries and the last `(s-1)*|Phi|` left out. Those last ones are empty appendants, each a short leader of height `h_L` = 886. The coefficients of v are rounded up from twice the heights (05), so `V >= 2 H_list`. Hence (R) holds again if

```
margin + g + (s+1)*|Phi|*K <= (s-1)*|Phi|*h_L
```

With `s >= 3` the factor `(s-1)/(s+1)` is at least 1/2, so if margin and g are small beside the right side, it is enough that K is somewhat below half the height of a short leader. That has not been shown [4].

## Halting

- **The machine halts, so the pattern appears.** From the halting symbol on, nothing is appended (03, 04). The step lemma still applies while its hypothesis holds, and each step takes at least `h_j - K > 0` from the slack. So after finitely many steps there is a state with `slack < margin + c_j` (and, coming from a step, at least margin): the next ossifier arrives behind the next leader, but by no more than about one entry. It starts from this: at least one character of tape data as C2 [9]; the ossifiers, whole and unused; the next leader and the table behind it; invisibles of earlier reads, and possibly of this one, still passing. The first A4 of the next ossifier crosses what invisibles it meets (f) and then meets the leftmost C2. That is collision (z): it makes an F, and the 14 cells `01101001101000` with it. An A4 and a C2 can meet in only one way, so no class has to be checked. What happens after the F does not matter.
- **It does not halt, so the pattern never appears.** Then the step lemma holds for every n, the slack stays positive, and no ossifier meets tape data. Every window of 14 cells lies in ether, in a glider, at a joint, or in one of the collisions (a) to (y), and the pattern is in none of them [2].

**Is tape left when the ossifier comes?** The reason can be read off 03. After the last append the slack is at most `V + g`, which is a little more than two passes of the list. When that append is made, at position `i < |Phi|` of its pass, the tag step still has `s*|Phi| - i - 1` entries to go, and behind it stand at least `s + 3` tag symbols, `|Phi|` characters each (the tape in front of the halting symbol is `C(q, c, A, B)`, of length `s - c + 1 + s(A + B)` with `c <= s - 2` and `A + B >= 1`). Together that is at least `2*|Phi|` characters more than two passes. That the rounding in `v`, g and the K of the entries read do not use this up is open [9].

**Invisibles during (z).** (z) is drawn alone, but invisibles go on coming from the right. Before the first A4 reaches the C2 they are ordinary crossings. One that arrives between then and the making of the F would meet the gliders inside (z), an Ebar, an A, a C1 or the F, and those meetings are not among (a) to (y). Either none arrives in that time or those meetings have to be worked out; neither is argued [9].

"The pattern does not appear" cannot be had more cheaply than through the whole induction: it depends on every class being right.

## A way that does not work

It is tempting to say that all reachable rows are words of one regular language over glider pieces, and to check that language. That is false in general: from such a description one could decide whether the pattern ever appears, and so whether the machine halts. The description of a border must contain the tape, which is an arbitrary word, together with the reason why the tape is what the cyclic tag system says.

Nor can the rows be described by slices of blocks after the first collisions. Blocks describe the initial row and the unread table; everything else is described only as a chain of gliders with distances.

## The gaps

Finite facts, each proved once by running the rule on a bounded patch. In this order:

- [3] **Outcomes. Asserted.** (a), (e), (f), and the crossing of the new C2 by the next Ebar in (h); the reading of `Y` and of `N`; acceptor and rejector on a primary and a standard component; preparation of a raw leader by each; the same for short leaders, and that a short leader otherwise behaves like a regular one; (z). For each: the outcome, the distances of 07 between everything that comes out, those inside a pair included, and the slacks that occur, of which there must be finitely many. Also open: between which sides of which gliders the 2 and the 3 of (w) are read.
- [1] **Exact places reproduce. Asserted.** (i) After an acceptor, a rejector or a short leader the next leader is prepared at the same exact place relative to the table behind it, and the leader `G` behaves as a prepared raw one. (ii) Appended characters come out with C2 gaps 18,18,14 or 18,10,14: argued is only how an Ebar gap turns into a C2 gap, and that `J` begins 8 further on than `I` (06). (iii) An acceptor or rejector leaves a component with the shape it had. All three are to be read off the outputs of [3] and then carried by the induction.
- [2] **Absence of the pattern. Asserted.** In ether, every glider in every phase, the blocks and their joints, and every patch of [3] except (z). Two pieces share only 2 cells and a window has 14, so the property must also be shown across borders.
- [4] **A crude K. Open.** From the exact outcomes of (a) and (f), and small enough for the inequality under "The number v".
- [5] **Room. Open.** The size of each patch of [3], and that patches do not overlap: C2s at least over 6 apart (asserted in 07; the smallest used is 10), the last pair and the invisible after it, the products of a reading before the next leader arrives. From these the margin for the sign rule, compared with each row of "The order of meetings", for appended moving data with its exact steps.

Then the induction, with no cells in it:

- **The gluing theorem. Proved** (above).
- [6] **The filling. Open** (from [1], [3], [5]). For each case of the step lemma the list of tiles and their agreement on the strips; that the pieces of all steps fit one numbering from left to right (guessed order for step n: the tape with its invisibles, the reading, the components, the preparation, then step n+1); the class sums above are its arithmetic. A version of the gluing theorem up to a given time, for the step that the halt interrupts.
- [10] **The first state and region 0. Open.** Argued: the classes at the start. Not argued: the exact places, the room, and (R). Region 0 holds the ossification of the whole initial tape, an induction over its Ebar with the same pieces as in a step.
- [7] **The inequality. Open** (from [1], [4], [6]). (R) for as long as the machine runs. The sum is argued under "The number v", given K.
- [8] **The encoding. Argued in 03 and 04**, to be proved: every pass appends while the machine runs, and nothing is appended from the halt on.
- [9] **The halt. Asserted.** That tape is left when the next ossifier comes, and that (z) shows the pattern while invisibles pass. The halting lemma itself, from the state where the step lemma stops, is to be proved.
