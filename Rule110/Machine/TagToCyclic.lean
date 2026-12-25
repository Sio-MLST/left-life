import Rule110.Machine.CyclicSim
import Rule110.Machine.TagRules

namespace Rule110

theorem TagSystem.stops_clean {Φ : Type} (T : TagSystem Φ) (_hd : 1 ≤ T.deletion) (tape : List Φ) (n : Nat)
    (hclean : ∀ k u x xs, n ≤ k → T.run k tape = some u → u = x :: xs → T.rule x = []) :
    ∀ L k u, n ≤ k → u.length ≤ L → T.run k tape = some u →
      ∃ k' t, T.run k' tape = some t ∧ T.step t = none ∧ ∀ x xs, t = x :: xs → T.rule x = [] := by
  intro L
  induction L with
  | zero =>
    intro k u hk hu hr
    match u, hu with
    | [], _ => exact ⟨k, [], hr, rfl, fun _ _ h => by cases h⟩
  | succ L ih =>
    intro k u hk hu hr
    cases hs : T.step u with
    | none => exact ⟨k, u, hr, hs, fun x xs h => hclean k u x xs hk hr h⟩
    | some u' =>
      match u, hs, hu, hr with
      | x :: xs, hs, hu, hr =>
        have hx := hclean k (x :: xs) x xs hk hr rfl
        have hr' : T.run (k + 1) tape = some u' := by simp only [TagSystem.run, hr]; exact hs
        simp only [TagSystem.step, hx, List.append_nil] at hs
        split at hs
        · cases hs
          have hlen : (xs.drop (T.deletion - 1)).length ≤ L := by
            simp only [List.length_drop, List.length_cons] at hu ⊢; omega
          exact ih (k + 1) _ (by omega) hlen hr'
        · exact absurd hs (by simp)

theorem exhausts_of_noMore (M : TM) (cfg : TMConfig M)
    (h : (tagOfTM M cfg).NoMoreAppendants (tagTape M cfg)) :
    (cyclicOfTM M cfg).Exhausts (cyclicTapeOfTM M cfg) := by
  have hP : 0 < (tagOrder M.m (M.t + 2)).length := List.length_pos_of_mem (tagOrder_complete _ _ (Phi.H cfg.γ))
  obtain ⟨n, t0, h0, hclean⟩ := h
  obtain ⟨k, t, hk, hstop, hc⟩ := TagSystem.stops_clean _ (by show 1 ≤ M.t + 2; omega) _ n hclean
    t0.length n t0 (Nat.le_refl _) (Nat.le_refl _) h0
  exact exhausts_of_halts_clean _ _ (tagOrder_complete _ _) (by omega) rfl hP _ t k hk hstop hc

theorem tag_halts_of_exhausts (M : TM) (cfg : TMConfig M)
    (h : (cyclicOfTM M cfg).Exhausts (cyclicTapeOfTM M cfg)) :
    (tagOfTM M cfg).HaltsFrom (tagTape M cfg) := by
  have hP : 0 < (tagOrder M.m (M.t + 2)).length := List.length_pos_of_mem (tagOrder_complete _ _ (Phi.H cfg.γ))
  exact halts_of_exhausts _ _ (tagOrder_complete _ _) (by omega) rfl hP _ h

theorem tagOrder_zero (m s : Nat) (hm : 0 < m) : (tagOrder m s)[0]? = some (.H ⟨0, hm⟩) := by
  cases m with
  | zero => omega
  | succ k => simp [tagOrder, List.finRange_succ]

theorem first_appendant_nonempty (M : TM) (cfg : TMConfig M) : (cyclicOfTM M cfg).app 0 ≠ [] := by
  intro h
  have hm : 0 < M.m := Fin.pos cfg.γ
  have hP : 0 < (tagOrder M.m (M.t + 2)).length := List.length_pos_of_mem (tagOrder_complete _ _ (Phi.H cfg.γ))
  have h0 : (tagOrder M.m (M.t + 2))[0] = Phi.H ⟨0, hm⟩ := by
    have := tagOrder_zero M.m (M.t + 2) hm
    rw [List.getElem?_eq_getElem hP] at this
    exact Option.some.inj this
  rw [cyclicOfTM, app_lt _ _ hP, h0] at h
  have hl := congrArg List.length h
  have hr : (tagOfTM M cfg).rule (.H ⟨0, hm⟩) = tagRule M cfg (.H ⟨0, hm⟩) := rfl
  rw [flatMap_encSym_length _ (tagOrder_complete _ _), hr, check_tagRule_H_length, List.length_nil] at hl
  exact absurd hl (Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.lt_of_lt_of_le hP (paddedSize_ge _))))

end Rule110
