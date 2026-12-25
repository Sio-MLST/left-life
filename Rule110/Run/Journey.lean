import Rule110.Run.Tile
import Rule110.Run.Ossify

namespace Rule110

namespace Journey

def W : Int := 16

open Check in
def boxB (d : Check.Data) (lo hi : Int) : Bool :=
  d.edges.all fun x => decide (lo - W ≤ x.1) && decide (x.2 ≤ hi + W)

open Check in
theorem box_of (d : Check.Data) (lo hi : Int) (h : boxB d lo hi = true) (len : d.edges.length = d.T + 1) :
    Box (lo - W) (hi + W) d.T (edgeL d) (edgeR d) := by
  intro t ht
  have hl : t < d.edges.length := by omega
  have mem : d.edges[t] ∈ d.edges := List.getElem_mem hl
  have x := List.all_eq_true.mp h _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at x
  have eL : edgeL d t = (d.edges[t]).1 := by
    unfold edgeL
    rw [List.getElem?_eq_getElem hl]
    rfl
  have eR : edgeR d t = (d.edges[t]).2 := by
    unfold edgeR
    rw [List.getElem?_eq_getElem hl]
    rfl
  rw [eL, eR]
  exact x

open Passes Check in
def tileRightB : Bool :=
  (List.range (TileC2.m0 + 1)).all fun m =>
    ((List.range (TileC2.run2.T + 1)).all fun s =>
      decide (m ≤ s → edgeR TileC2.run2 s ≤ (advanceN m CrossC2.e).hi + 8)) &&
    decide ((advanceN TileC2.run2.T (moved TileC2.b TileC2.Z CrossC2.e)).hi + 8 ≤ (advanceN m CrossC2.e).hi) &&
    decide ((advanceN TileC2.run2.T (moved TileC2.a TileC2.Y CrossC2.c)).d + reachC2 ≤ (advanceN m CrossC2.e).hi)

open Passes Check in
def tileLeftB : Bool :=
  (List.range (TileC2.run2.T + 1)).all fun s =>
    decide (min (CrossC2.c.d + lowC2 - 8) ((advanceN TileC2.run2.T (moved TileC2.b TileC2.Z CrossC2.e)).lo - 7)
      ≤ edgeL TileC2.run2 s)

open Passes Check in
theorem tileBox_C2 : TileBox CrossC2.c CrossC2.e TileC2.run2.T (edgeL TileC2.run2) (edgeR TileC2.run2) TileC2.a TileC2.Y
    TileC2.b TileC2.Z TileC2.m0 := by
  have l : tileLeftB = true := by decide +kernel
  have r : tileRightB = true := by decide +kernel
  have rm : ∀ m, m ≤ TileC2.m0 → _ := fun m hm => List.all_eq_true.mp r m (List.mem_range.mpr (by omega))
  refine ⟨fun s hs => ?_, fun m hm s hms hs => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · exact of_decide_eq_true (List.all_eq_true.mp l s (List.mem_range.mpr (by omega)))
  · have x := rm m hm
    simp only [Bool.and_eq_true] at x
    exact of_decide_eq_true (List.all_eq_true.mp x.1.1 s (List.mem_range.mpr (by omega))) hms
  · have x := rm m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at x
    exact x.1.2
  · have x := rm m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at x
    exact x.2

theorem box_A4 : Box (min CrossA4.a.lo CrossA4.e'.lo - W) (CrossA4.e.hi + W) CrossA4.run.T (Check.edgeL CrossA4.run)
    (Check.edgeR CrossA4.run) :=
  box_of _ _ _ (by decide +kernel) (by decide +kernel)

theorem box_take : Box (Ossify.a.lo - W) (Ossify.e.hi + W) Ossify.run.T (Check.edgeL Ossify.run)
    (Check.edgeR Ossify.run) :=
  box_of _ _ _ (by decide +kernel) (by decide +kernel)

end Journey

end Rule110
