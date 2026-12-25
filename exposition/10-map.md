# Map: where the proof stands

It says what is proved, what is open, and where each panel of 07 and each step of 08 stands in Lean. It adds no
mathematics; where the chapters and this map differ, check the chapter and the Lean.

**Where it stands.** The translation from a Turing machine to a row is proved. So are the gluing theorem and many of the
single collisions. The induction saying that the row then behaves as intended is not: it is the one `sorry` under the
headline theorem, `halts_iff_signal` (`Open/Simulation.lean`). The results of chapters 07 and 08 are not yet connected to it.

**A place to start: `acceptor_hands_I`** (`Open/Run/Handover.lean`). The acceptor has just turned a standard component
(block I) into moving data and runs on towards a second one. To prove: along a border that moves at most one cell per step,
the row left from that run agrees with the row holding the acceptor and the second component (`Handover` in
`Run/Clauses.lean`; 08, gluing). Everything else tried of `Accepts .I` is in `Run/Cluster/Accepts.lean`.

The rejector's version is proved: `hands_I` in `Run/Cluster/RejectsH`, by `Hand.hands_checked` (`Run/Cluster/Handover`).
That takes one output glider; the acceptor leaves three A. With the three moved back by `Hand.back run.T` and the straight
border `Hand.cut inp`, the check `Hand.stripB` is true up to step 600 and false by step 800 of the 881. So another border
is probably needed. How hard that is, is not known, and the statement itself has not been tested any further.

## 1. What is open, in order

Numbers are the gaps of 08, in 08's order.

| Gap | Needs | What depends on it |
|---|---|---|
| [3] outcomes | Reading Y with its distances; the hand-over after an acceptor, and two components in one run; preparation of K and L by acc and by rej; short leader reading; (z). For reading N: the neighbouring C2 at the left border as part of the statement. The `over` of 3 across the rejector, which is in no statement. | [1], [2], [4], [5], [6] |
| [1] exact places reproduce | the outputs of [3] | [6], [7], [10] |
| [2] absence of the pattern | every patch of [3] except (z), ether, gliders, joints, and across borders | the "does not halt" half |
| [4] a crude K | exact outcomes of (a) and (f) (both proved) as a row count | [7] |
| [5] room | patch sizes; lower bounds on gaps; the exact steps of appended moving data (from [3]) | [6], `journey_*` |
| [6] the filling | [1], [3], [5]; `journey_cross`, `journey_take`; a numbering of pieces; the gluing theorem up to a given time | [7], [9], the theorem |
| [10] first state and region 0 | exact places, room, and (R) at the start | [6]'s induction has no start without it |
| [7] the inequality | [1], [4], [6]; `Slack.slack_carries` for the arithmetic | "does not halt" |
| [8] encoding | mostly in Lean already (see the table in section 4) | [7], [9] |
| [9] the halt | `halt_signal`; that tape is left; invisibles during (z) | "halts" |
| reading's left border | the neighbouring C2 as part of `ReadsY`, `ReadsN`, `ShortReads`; `Run/Cluster/Borders` has facts for N | [3], [6] |
| headline | [2], [6], [7], [9], [10] | `halts_iff_signal`, hence `rule110_weakly_universal` |

### Particular questions

- (u): `Accepts` states pair to next component and component to its pair; 07 gives three rows. Are they the same?
- (w): between which sides of which gliders the 2 and the 3 are read is not settled. From the right side of L's last
  Ebar to the left side of the prepared first Ebar, in the block layout, is over 0, not 3.
- (w), (x): do the column statements mod 8 with `V`, `g` say "over 1"? No written link.
- (y): `Rejects` returns the rejector only up to `Same` and states its `up`; no `over` is stated for it.
- 07's table gives "component to rej up 0"; `Rejects` states "rej to component up 2". Is one enough?
- Gluing: 08 names `eq_evolve`; `eq_evolve_pieces` has a different overlap condition. Which is to be used is undecided.

## 2. How to read the tables

States:

- **proved**: the theorem was read and `#print axioms` shows no `sorryAx` (only `propext`, `Classical.choice`,
  `Quot.sound`, or fewer).
- **proved in part**: some clauses of the panel or piece are in such a theorem; the last column says which are not.
- **stated, unproved**: a Lean statement exists (a `def ... : Prop` with no theorem, or a theorem with `sorry`).
- **not stated**: no Lean statement found.
- **not checked**: it could not be told whether the Lean says what the chapter says.

Four things that hold for every row:

1. **One placement.** `Collides L R c Q` (`Rule110/Run/Meeting.lean`) says there EXIST inputs `l`, `r` with these
   properties whose run is this. It is not "every input in this class". Moving a run to another place and time is
   `transport`, `transport0`, `arrive` (same file), with `Same`.
2. **No signal inside.** Every `Meeting` and `Span` has the field `quiet`: the 14 cells do not occur during that run.
3. **The signal and the headline.** `rule110_weakly_universal` (`Rule110/Proof.lean`) rests on `halts_iff_signal`
   (`Open/Simulation.lean`), which is `sorry`.
4. **The reading statements have no condition about the neighbouring C2 at the left border.** `reads_N_unbordered`
   proves `Clauses.ReadsN`, but reading N is not complete.

Two measures in the statements:

- `ColStep a b r`: the difference of the LEFT columns of `a` and `b`, in cells, mod 8. It counts cells on purpose.
  Within one patch of ether over = dx / 2, so over mod 4 is dx mod 8; across other gliders the difference can be odd.
- `AtRaw v`: `up` mod 6 along the path from the last glider on the left through the raw leader's first gliders. For
  K and L it is 0 and 3 after a rejector or a short leader, and 3 and 0 after an acceptor.

- Which period: every Ebar and E^n is read one period before the table of 02, L and R alike. Classes, distances between
  two Ebars and D are the same; an exact `up` from an A^n to an Ebar is 6 more, an exact `over` from a C2 to an Ebar 4 more.

File names below are under `Rule110/` unless they start with `Open/`. "Clauses" is `Run/Clauses.lean`; `Run/...` and
`Encode/...` are folders.

## 3. Chapter 07, panel by panel

| Panel | Lean | State | What is missing |
|---|---|---|---|
| (a) Ebar crosses C2 | `cross_C2`, `Run/Crossings` | proved in part | All four distances are there. "incoming C2 → outgoing C2 = over 3" is not stated. "Only one crossing collision" is not stated. |
| (b) two Ebar through one C2 | none for two Ebar | not stated | The "if and only if". |
| (c) two C2 against one Ebar | `ebar_passes_C2`, `Run/Tile` (list of length 2) | proved in part | "If" only, with C2 gaps `over >= 10` and `2 mod 4` (`Spaced`) and a room bound `sep`. "Only if" not stated. The outgoing spacing of the C2s is only implicit in `cs.map (moved ..)`. |
| (d) rows through rows | `ebar_passes_C2`, `ebar_passes` (`Run/Passes`) | proved in part | One Ebar through any number of C2s. Several Ebars through them is not stated. |
| (e) ossification | `ossify` (`Run/Crossings`), `ebar_ossified` (`Run/Ossify`) | proved in part | A4 → Ebar up 5 gives a C2, over 0 from that Ebar; with any A4s behind. Not stated: the old C2, the second Ebar, "new C2 → old C2 over 2" (that last is in `journey_take`, `sorry`). "Up 1 and up 2 fail" not stated. |
| (f) Ebar crosses A4 | `cross_A4` (`Run/Crossings`), `ebar_crosses_A4s` (`Run/Ossify`) | proved in part | Up 0 crosses, and both "up 5" distances, for one A4; any number of A4s spaced `up >= 71`, `5 mod 6`. "Only if" not stated. The two-A4 labels are not stated as such. |
| (g) what follows an invisible | pieces: `cross_A4` | not stated | The table k = 0 / k = 1 for a second Ebar. |
| (h) what follows moving data | pieces: `ossify`, `cross_C2` | not stated | All of its values (up 5, 4, k, 4) as a composite; k = 4 / 5. |
| (i) Y read, then pri | `ReadY.meets` (`Run/Cluster/Acc`); `AcceptsH` (`Run/Cluster/Accepts`); `Clauses.ReadsY`, `Clauses.Accepts .H` | proved in part; statements unproved | `ReadY.meets`: four C2 and block G give Ebar, Ebar, A, A, A; no theorem there states the tape gaps of the chosen input (`found tape`). `AcceptsH`: that acceptor on H gives moving data and goes on the same, with `up_at` 0. Missing for `Accepts .H`: the hand-over in `NextMet`. The two are separate runs, not composed. |
| (j) N read, then pri | `reads_N_unbordered` (`Run/Cluster/ReadsN`), `rejects_H` (`Run/Cluster/RejectsH`) | proved in part | `rej → pri up 2` is in both. "prep → rej up 0" is not stated. The "In td, prep, pri → Out inv, rej" composite (rej deletes pri) is two theorems, not composed. |
| (k) acceptor, later component | `AcceptsI`, `AcceptsJ` (`Run/Cluster/Accepts`); `Clauses.Accepts .I`, `.J`; `AcceptsTwo`, `AcceptsGap` (`Open/Run/Acceptor`) | proved in part; statements unproved | One component: the run, moving data, the same acceptor out, the pair behind, `up` 5 and over 1 to the next I or J, the classes at a raw leader, `up_at` 4. Missing: the hand-over in `NextMet`, and two components in one run. |
| (l) rejector, later component | `rejects_I`, `rejects_J` (`Run/Cluster/Rejects`, `RejectsJ`) | proved in part | Incoming up 2; rej goes on as the same glider (`Same`), moved up 5; next I or J up 2; raw leader up 0 (K) or 3 (L). "component → rej up 0" is not stated. |
| (m) reading with what came before | `reads_N_unbordered`, `Borders.preceding_all` (`Run/Cluster/Borders`) | proved in part (N only) | Stated: incoming prep → outgoing inv up 3 (`AcrossTape`). The preceding Ebar is in `preceding_all`, as agreement of rows at one placement. Not stated: "k" and "outgoing → incoming up 2" as classes. Y: nothing. |
| (n) prepared by acceptor | `Clauses.PreparesK x 0`, `PreparesL x 3` (x = acceptor) | stated, unproved | All. These Props speak of acc meeting raw, not of "md → prep k = 0". |
| (o) prepared by rejector | `reads_N_unbordered`, `rejects_H/I/J`, `Clauses.PreparesK x 0`, `PreparesL x 3` | proved in part | Stated: inv → rej up 4 (`Reading rej 4`); rej before → after, 1 across H and 5 across I, J (`Rejects`). Not stated: rej → prep 2, inv → prep = 2, the sum `10c + 2`. |
| (p) raw leader by acceptor | `LeaderDesign.raw_place`, `raw_place_L` (`Run/Cluster/Design`); `AtRaw 3` for K, `0` for L inside `Accepts` | proved in part | The design fact is in columns mod 8 (`ColStep`), not in up. That an acceptor reaches it in this class is inside the unproved `Accepts`. |
| (q) raw leader by rejector | `rejects_H/I/J` (`NextMet`: `AtRaw 0` for K, `AtRaw 3` for L) | proved in part | The rejector arrives at the raw leader in class. The preparation itself (Out: prep) is `PreparesK/L`, unproved. |
| (r) after a short leader | `Clauses.ShortReads`, `ShortMet` | stated, unproved | All. Design facts `LeaderDesign.short_leader_21`, `RejectsI.short_step`, `RejectsJ.short_step` are proved. The "asserted" sentence about short leaders is not stated. |
| (s) first md after invisible | `reads_N_unbordered` (`NextOver [.G] .H ... 1`), `Accepts` (`OverAt p1 o1 false 2`) | proved in part | Proved: second invisible → primary component over 1, after N. Not proved: component → pair; after Y nothing. |
| (t) invisibles | `reads_N_unbordered` (`Invisibles`, `OverAt c1 i1 false 1`), `Borders.neighbour_all` | proved in part (N only) | `td2 → inv 1`. `td1 → td2 2` is built into the chosen neighbour (over 10) and the invisibles' crossing of it is in `neighbour_all`. Y: nothing. |
| (u) md after md | `AcceptsI`, `AcceptsJ` (`over_component`, `over_I`, `over_J`); `Accepts`, `AcceptsTwo` (`Over o2 o3 3`) | proved in part | Component → its pair 2 and pair → next component 1, each from a one-component run. `md → md = over 3` in one run of two components is unproved. |
| (v) reading position | `reads_N_unbordered` (`Across ... Over d p 1`), `Borders.preceding_all`, `cross_C2` | proved in part (N only) | The input condition `td → prep 1`. That each preparation leaves "previous incoming Ebar → prep = over 1" is (w), (x), (y), none complete. |
| (w) after short leader | `ShortReads`, `ShortMet` (`NextReadRaw`, `V + g`) | stated, unproved | All. Whether `ColStep` mod 8 with `V`, `g` says "2 + 3 = 1": not checked. |
| (x) after accepted appendant | `Accepts` (`NextReadRaw [b] .K m X o2 (V + g)`); `LeaderDesign.leader_gap`, `raw_place` | stated, unproved | `leader_gap` and `raw_place` (both 3, columns mod 8) are proved. That their sum with the collision gives over 1: not checked. |
| (y) after rejected appendant | none | not stated | `Rejects` has no `over` clause, so the steps "across the rej × component = 3" and the sum `6c + 1` are nowhere. |
| (z) halting | `halt_signal` (`Open/Run/Halting`) | stated, unproved | It states only that ossifiers meeting a character of tape data give the signal at some time. The steps 1 to 6, the F, and invisibles passing meanwhile are not stated. |

The collision table of 07 is covered by the rows above. "What the clusters are made of": the blocks and their gliders
are typed in `Encode/BlockLayout`; `block_class_E`, `block_class_F` (each step up 4, over 3) and `block_seams` are proved.

## 4. Chapter 08, piece by piece

| Piece | Lean | State | What is missing |
|---|---|---|---|
| Gluing theorem | `Gluing.eq_evolve` (`Run/Gluing`); a second form `eq_evolve_pieces` (`Run/Pieces`) | proved | Neither is used yet: no borders or fillings exist. The "up to a given time" form is not stated. |
| Only finitely many A4s | `StartAgree.evolve_agree` (`Run/StartAgree`) | proved | Not used yet. |
| Row 0 is the clusters | `blocks_carry_clusters` (`Run/Start`) | proved | |
| Tiles: one Ebar through C2s | `c2_tile`, `ebar_passes_C2` (`Run/Tile`) | proved | Carries a room hypothesis `sep`. |
| Tiles: one Ebar through A4s, ossified | `ebar_crosses_A4s`, `ebar_ossified` (`Run/Ossify`) | proved | Room hypotheses `dist`. |
| One Ebar through C2s, then to the ossifiers | `journey_cross`, `journey_take` (`Open/Run/Journey`) | stated, unproved | All. |
| n Ebars through m C2s | none | not stated | |
| State on a border (`S_n`, `State(P; w, j, a)`) | only `Spaced`, `Spaced4`, `C2Apart`, `A4Apart` | not stated | The state itself. |
| Step lemma, inside a step, between two components | none | not stated | `Rejects` is the one-component collision for the rejector. |
| Base case: classes at the start | `block_movingDataClass`, `block_seams`, `LeaderDesign.head_step` | proved in part | Not found as statements: all A4s up 5 for the whole left side; first ossification up 17; last Ebar of tape → leader up 0, over 1. |
| Base case: first state and region 0 | none | not stated | |
| Cluster collision cut into meetings; slack values | `transport`, `transport0`, `arrive` | proved in part | Only one placement per collision; "one run for each value of the slack" not stated. |
| Ossifiers: A4 → Ebar class (table g, h) | `ebar_crosses_A4s`, `ebar_ossified` | proved in part | The two-row table from old Ebar to new Ebar is not stated. |
| Tape: old → new over 3, first C2 → first Ebar over 3 | hypotheses of `ebar_passes_C2`; `Invisibles`, `MovingData` | proved in part | That a newly made C2 is 2 mod 4 from the old one: `journey_take`, unproved. |
| Ebar made: invisibles | `Invisibles` in `reads_N_unbordered` (up 1, over 3) | proved in part | N only; `AcrossTape` gives the up-3 term. The "k + 5" sum is not stated. |
| Ebar made: moving data (Y) | `AcceptsH/I/J`; `Accepts`, `AcceptsTwo`, `AcceptsGap` | proved in part | One component's pair (`moving`). Between pairs, all. `spreadBound = 8000` in `Open/Run/Acceptor` and `slotBound = 8000` are guessed numbers. |
| Ebar made: raw placement | `raw_place`, `raw_place_L`, `leader_gap` | proved | As design facts in columns. |
| Next leader, accepted | `PreparesK`, `PreparesL` | stated, unproved | |
| Next leader, rejected (`10c + 2`, `6c + 1`) | `rejects_H/I/J` give the classes at the raw leader | proved in part | Preparation and both sums. No induction over the components of an appendant. |
| Next leader, short | `ShortReads` | stated, unproved | |
| Borders of a meeting (strips) | `Clauses.Handover`, `HandsOver`; proved inside `rejects_*`, `reads_N_unbordered`, `Borders.*` | proved in part | Not connected to `Gluing.eq_evolve`. Reading N's borders are separate theorems, not part of `ReadsN`. |
| Crossings keep classes | `over_moved`, `c2apart_moved` (`Run/Passes`) | proved in part | For C2 pairs. For Ebar pairs the form `crossed b Z n e` gives the same displacement by count; no lemma states that their class is kept. |
| Order of meetings (`D = 3*over - 2*up`) | none | not stated | The proved tiles use their own room hypotheses. |
| Room [5] | hypotheses `sep`, `dist`, `pairGap`, `clearance` | proved in part | No statement that the run keeps them. |
| v: `V >= 2 H_list` | `BlockDesign.twice_list_height`, `block_leftV` (`Encode/`) | proved | In the scaled row units of `aHeightScaled`; not connected to `Slack.Bounds`. |
| v: (R) carried over steps | `Slack.R_first`, `Slack.slack_carries` (`Run/Slack`) | proved, as arithmetic | `s`, `V`, `K`, `g`, `margin` and `SlackStep` are assumed; nothing ties them to the glider run. K is not bounded. |
| Encoding: appends keep coming | `appends_often`, `tape_stays_nonempty` (`Run/Trace`, `Machine/`), `tm_to_cyclic` | proved | "Nothing is appended from the halt on": not checked. |
| Halting: slack runs out, (z) | `halt_signal` | stated, unproved | The lemma from the state where the step lemma stops is not stated. "Tape is left" not stated. |
| Absence of the pattern | field `quiet` of every proved `Meeting`, `Span`; `Handover` strips | proved in part | Only for the patches proved; "nothing else collides" is not stated. |

## 5. One panel followed through: (a)

**The chapter.** In: C2, Ebar. Out: Ebar, C2. incoming C2 → incoming Ebar over 3; outgoing Ebar → incoming C2 over 3;
incoming Ebar → outgoing C2 over 0; hence outgoing Ebar → outgoing C2 over 2.

**The words in Lean.** A glider is a `PlacedGlider`: kind, phase `t`, place `d`. It is a whole line in time, so a
distance can be taken between an incoming and an outgoing one. `col false` and `col true` are its left and right
columns. `Over a b r` takes the right column of `a` and the left column of `b`, and says over mod 4 is `r`.
`OverAt a b false r` is left column to left column; `OverAt a b true r` is right to right. Over is half the column
difference (`overOf`).

**The inputs** (`Run/Crossings.lean`, namespace `CrossC2`). They are design, typed in:

```
def c : PlacedGlider := Check.glider (.C2, 0, 0)
def e : PlacedGlider := Check.glider (.Ebar, 0, 65)
found run : Check.Data := search [c, e] 600 (done [.Ebar, .C2])
def e' := Check.glider (run.out.getD 0 (.Ebar, 0, 0))
def c' := Check.glider (run.out.getD 1 (.C2, 0, 0))
```

`found` searches while compiling and proves nothing: it proposes the run, its end time, its edges and its outputs.

**The check.** `out_eq` says the output list is `[e', c']`. `checked : meetingB [c, e] run = true` is run by the
kernel (`decide +kernel`): it steps the packed stretch of row and compares the end with the two proposed gliders.
`meets` turns this into a statement about `step`, using `meeting_sound` (`Fast/CollisionCheck`) and `out_wide` (the two
outputs move apart for ever):

```
theorem meets : Meeting run.T (edgeL run) (edgeR run) [c, e] [e', c']
```

Its field `run` is the fact itself: `evolve run.T (rowOf [c, e]) = rowOf [e', c']`, on the infinite row. `outside`
says both sides stay ether outside the edges, and `quiet` that the signal does not occur.

**The statement** (`cross_C2`), clause by clause:

| Chapter | Lean clause |
|---|---|
| In C2, Ebar; Out Ebar, C2 | `c.kind = .C2`, `e.kind = .Ebar`, `e'.kind = .Ebar`, `c'.kind = .C2`, `Meeting T eL eR [c, e] [e', c']` |
| incoming C2 → incoming Ebar over 3 | `Over c e 3` |
| outgoing Ebar → incoming C2 over 3 | `OverAt e' c false 3` |
| incoming Ebar → outgoing C2 over 0 | `OverAt e c' true 0` |
| outgoing Ebar → outgoing C2 over 2 | `Over e' c' 2` |

It also says `Clear [c] [e]` (the two fly and never come closer than 4 cells before the run) and `Envelope 7 ...`
(the edges stay within 7 cells of the gliders), which later tiling uses. The proof is the list of the facts above, each
distance by `over_of` or `overAt_of` on a `decide +kernel`.

**What it is for.** `c2_tile` (`Run/Tile`) adds the room facts, and `ebar_passes_C2` is the induction over any number
of C2s: rows (c) and (d) of the table in section 3.
