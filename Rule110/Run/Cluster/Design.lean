import Rule110.Run.Clauses

namespace Rule110

namespace LeaderDesign

open Clauses

def stepB (l : List PlacedGlider) (i j : Nat) (r : Int) : Bool :=
  match l[i]?, l[j]? with
  | some a, some b =>
    match a.col false, b.col false with
    | some x, some y => decide ((y - x) % 8 = r % 8)
    | _, _ => false
  | _, _ => false

theorem step_spec (l : List PlacedGlider) (i j : Nat) (r : Int) (h : stepB l i j r = true) :
    ∃ a b, l[i]? = some a ∧ l[j]? = some b ∧ ColStep a b r := by
  unfold stepB at h
  split at h
  · rename_i a b ha hb
    split at h
    · rename_i x y hx hy
      exact ⟨a, b, ha, hb, x, y, hx, hy, of_decide_eq_true h⟩
    · cases h
  · cases h

theorem leader_gap : BlockGColStep 3 :=
  step_spec (cluster [.G]) 0 3 3 (by decide +kernel)

def deleted : List Block := (appendantBlocks (List.replicate 6 .Y)).tail

theorem raw_place : RawPlace .K 3 := by
  obtain ⟨h, k, eh, ek, s⟩ := step_spec (cluster (deleted ++ [.K])) 0 ((cluster deleted).length + 3) 3 (by decide +kernel)
  exact ⟨deleted, h, k, rfl, eh, ek, s⟩

theorem raw_place_L : RawPlace .L 3 := by
  obtain ⟨h, k, eh, ek, s⟩ := step_spec (cluster (deleted ++ [.L])) 0 ((cluster deleted).length + 3) 3 (by decide +kernel)
  exact ⟨deleted, h, k, rfl, eh, ek, s⟩

theorem short_leader_21 : ((cluster [.L])[3]?).map (fun g => ((advanceN 21 g).kind, (advanceN 21 g).t, (advanceN 21 g).d)) =
    ((cluster [.K])[3]?).map (fun g => (g.kind, g.t, g.d)) := by
  decide +kernel

def headB (c c' : Block) (u : Int) : Bool :=
  match (cluster [c, c'])[0]?, (cluster [c, c'])[(cluster [c]).length]? with
  | some a, some b =>
    match a.upKey 0 false, b.upKey 0 false, a.col false, b.col false with
    | some k, some k', some x, some y =>
      decide ((k' - k) % 14 = 0 ∧ (k' - k) / 14 % 6 = u ∧ (y - x) % 2 = 0 ∧ overOf (y - x) % 4 = 3)
    | _, _, _, _ => false
  | _, _ => false

theorem head_spec (c c' : Block) (u : Int) (h : headB c c' u = true) :
    ∃ a b, (cluster [c, c'])[0]? = some a ∧ (cluster [c, c'])[(cluster [c]).length]? = some b ∧
      UpAt a 0 false b 0 false 0 u ∧ OverAt a b false 3 := by
  unfold headB at h
  split at h
  · rename_i a b ha hb
    split at h
    · rename_i k k' x y hk hk' hx hy
      obtain ⟨u1, u2, o1, o2⟩ := of_decide_eq_true h
      exact ⟨a, b, ha, hb, ⟨k, k', hk, hk', by omega, by simpa using u2⟩, x, y, hx, hy, o1, o2⟩
    · cases h
  · cases h

theorem head_step : ∀ c' ∈ [Block.I, .J], headB .H c' 1 = true ∧ headB .I c' 5 = true ∧ headB .J c' 5 = true := by
  decide +kernel

end LeaderDesign

end Rule110
