# Overview

What is proved, by which steps, and which file holds what.

## Statement

There is one fixed pattern, the 14 cells `01101001101000`, such that for every Turing machine there is a simple (primitive
recursive) translation from its inputs to rows of cells, each row periodic far to the left and far to the right, with:

> the machine halts on the input **iff** the pattern appears somewhere, at some time, when Rule 110 runs from the row.

That is weak universality: "weak" because the row is not blank but periodic at both ends. The translation must be simple,
since one that could itself decide halting would make the statement empty. One translation per machine is enough: the
machine may be a universal one.

## The strategy

The statement above mentions no strategy, and an auditor needs only the statement. The proof here goes this way.

Its method is induction, not computation.

1. A Turing machine is carried out by a tag system, and that by a cyclic tag system (03, 04).
2. A cyclic tag system is laid out as one row of gliders (05, 06).
3. **If all earlier meetings went right, the distances are right, and so the next meeting goes right.** This is the heart. The distances
   are what the induction concludes; assuming them would be assuming the theorem. It is an induction on the steps of the
   cyclic tag system, for any tape: each step leaves the gliders placed right for the next (08, the step lemma).
4. It stands on a fixed handful of **local facts**: what comes out when two kinds of glider meet in a given class. They do not depend on
   machine, tape or time. Only these are evaluated, once each, inside the proof. The tape is unary and exponentially long, and nothing about it is ever computed.
5. That right meetings add up to the actual run is the gluing theorem (08), and it is proved.
6. When the machine halts, nothing more is appended. Then an ossifier meets tape data, and that collision makes an F glider and the
   signal; it happens in no other case (07 (z)). That tape is left over for it is stated as an open theorem.

The construction is used exactly as it is, empty appendants and short leaders included. What is asserted without proof is stated
as an open theorem, not designed around. No proof in which right arrival is assumed is on this path.

## Short names

A **block** (A to L) is a fixed stretch of the starting row (06). A **cluster** is a group of gliders that act together:
`pri` and `std` are the primary and standard **components** of an appendant (blocks H, and I or J), `prep` and `raw` a
leader ready and not ready to read (G, and K or L), `acc` and `rej` the acceptor and rejector, `td`, `md` and `inv` tape
data, moving data and invisibles. The full table is at the start of 07.

## The chain

| Step | From | To | What carries the machine's state | File |
|---|---|---|---|---|
| 1 | Turing machine and tape | tag system | the two halves of the tape as numbers in base s, written in unary; the symbol under the head is in the alignment | 03 |
| 2 | tag system | cyclic tag system: a word of Y and N, and a list of appendants read round and round | each symbol is a block with one Y; its position picks the appendant | 04 |
| 3 | cyclic tag system | one row of Rule 110, built from twelve blocks | the tape as moving data in the middle, the appendants repeated to the right, ossifiers repeated to the left | 05, 06 |
| 4 | the row | its run | gliders and the distances between them | 02, 07, 08 |

## One step of the machine inside Rule 110

- **Ossifiers** (four A4) come from the left. Each turns one character of moving data (four Ebar) into standing tape data
  (four C2).
- A **leader** comes from the right and reads the first character of tape data. Y makes an **acceptor**, N a **rejector**;
  both run right, into the appendant that follows the leader. Two **invisibles** go left and pass through everything.
- The acceptor turns the appendant into new moving data, which crosses the tape and is ossified at its end. The rejector
  erases the appendant. Either is then absorbed by the next raw leader, which it makes ready to read.
- **Halting:** no more is appended. An ossifier finds no moving data, hits tape data, and an F glider comes out, with the pattern.

## Why it can be proved

- The outcome when two gliders meet depends only on a **class**: `up` mod 6 for A against Ebar, `over` mod 4 for C2 against Ebar
  (02). So there are finitely many kinds of collision, each settled by one finite run.
- The class at a meeting is a sum of distances fixed where the gliders were made (07). Crossings do not change it.
- So it is an induction: if all earlier collisions were the right ones, the distances are right, and so the next one is
  right (08). The distances must come out of the induction; assuming them is assuming the theorem.
- Lengths of appendants are multiples of 6 because a rejected one must leave the next leader right mod 4 (even) and its
  invisibles right mod 6 (a multiple of 3).

## What is not settled

The list at the end of 08. The weightiest: the step lemma, with room enough between
close meetings; and that the signal appears nowhere else.
