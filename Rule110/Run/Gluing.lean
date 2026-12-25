import Rule110.Claim

namespace Rule110

def Region (k : Nat → Nat → Int) (n t : Nat) (x : Int) : Prop :=
  (∀ m, n = m + 1 → k m t ≤ x) ∧ x ≤ k n t + 1

namespace Gluing

theorem border_le {k : Nat → Nat → Int} (hmono : ∀ n t, k n t ≤ k (n + 1) t) (t : Nat)
    {n m : Nat} (h : n ≤ m) : k n t ≤ k m t := by
  induction h with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans ih (hmono _ t)

theorem first_border (k : Nat → Nat → Int) (t : Nat) (x : Int) (h : ∃ n, x ≤ k n t) :
    ∃ n, x ≤ k n t ∧ ∀ m, n = m + 1 → k m t < x := by
  obtain ⟨N, hN⟩ := h
  induction N with
  | zero => exact ⟨0, hN, fun m hm => by omega⟩
  | succ N ih =>
    by_cases hx : x ≤ k N t
    · exact ih hx
    · refine ⟨N + 1, hN, fun m hm => ?_⟩
      have e : m = N := by omega
      subst e
      omega

theorem agree_chain {k : Nat → Nat → Int} {G : Nat → Nat → Int → Bool}
    (hagree : ∀ n t x, k n t ≤ x → x ≤ k n t + 1 → G n t x = G (n + 1) t x)
    (t : Nat) (x : Int) {n m : Nat} (h : n ≤ m) :
    (∀ j, n ≤ j → j < m → k j t ≤ x ∧ x ≤ k j t + 1) → G n t x = G m t x := by
  induction h with
  | refl =>
    intro _
    rfl
  | @step m h ih =>
    intro hs
    have h1 : G n t x = G m t x := ih (fun j hj hjm => hs j hj (Nat.lt_succ_of_lt hjm))
    have h2 := hs m h (Nat.lt_succ_self m)
    exact h1.trans (hagree m t x h2.1 h2.2)

theorem agree_of_le {k : Nat → Nat → Int} {G : Nat → Nat → Int → Bool}
    (hmono : ∀ n t, k n t ≤ k (n + 1) t)
    (hagree : ∀ n t x, k n t ≤ x → x ≤ k n t + 1 → G n t x = G (n + 1) t x)
    {t : Nat} {x : Int} {n m : Nat} (h : n ≤ m) (hn : Region k n t x) (hm : Region k m t x) :
    G n t x = G m t x := by
  apply agree_chain hagree t x h
  intro j hnj hjm
  have hr : x ≤ k n t + 1 := hn.2
  have hnk : k n t ≤ k j t := border_le hmono t hnj
  cases m with
  | zero => omega
  | succ p =>
    have hl : k p t ≤ x := hm.1 p rfl
    have hjp : k j t ≤ k p t := border_le hmono t (Nat.le_of_lt_succ hjm)
    exact ⟨by omega, by omega⟩

theorem agree {k : Nat → Nat → Int} {G : Nat → Nat → Int → Bool}
    (hmono : ∀ n t, k n t ≤ k (n + 1) t)
    (hagree : ∀ n t x, k n t ≤ x → x ≤ k n t + 1 → G n t x = G (n + 1) t x)
    {t : Nat} {x : Int} {n m : Nat} (hn : Region k n t x) (hm : Region k m t x) :
    G n t x = G m t x := by
  cases Nat.le_total n m with
  | inl h => exact agree_of_le hmono hagree h hn hm
  | inr h => exact (agree_of_le hmono hagree h hm hn).symm

theorem parents {k : Nat → Nat → Int} {n t : Nat} {x y : Int}
    (hx : x ≤ k n t) (hleft : ∀ m, n = m + 1 → k m t < x) (hlo : x - 1 ≤ y) (hhi : y ≤ x + 1) :
    Region k n t y := by
  refine ⟨fun m hm => ?_, by omega⟩
  have := hleft m hm
  omega

theorem child {k : Nat → Nat → Int}
    (hmove : ∀ n t, k n t - 1 ≤ k n (t + 1) ∧ k n (t + 1) ≤ k n t + 1)
    {n t : Nat} {x : Int} (hx : x ≤ k n t) (hleft : ∀ m, n = m + 1 → k m t < x) :
    Region k n (t + 1) x := by
  refine ⟨fun m hm => ?_, ?_⟩
  · have h1 := hleft m hm
    have h2 := (hmove m t).2
    omega
  · have h3 := (hmove n t).1
    omega

theorem eq_evolve (k : Nat → Nat → Int) (G : Nat → Nat → Int → Bool) (start : Row)
    (hmove : ∀ n t, k n t - 1 ≤ k n (t + 1) ∧ k n (t + 1) ≤ k n t + 1)
    (hmono : ∀ n t, k n t ≤ k (n + 1) t)
    (hcover : ∀ (t : Nat) (x : Int), ∃ n, x ≤ k n t)
    (hrule : ∀ n t x, Region k n t (x - 1) → Region k n t x → Region k n t (x + 1) →
      Region k n (t + 1) x → G n (t + 1) x = table (G n t (x - 1)) (G n t x) (G n t (x + 1)))
    (hagree : ∀ n t x, k n t ≤ x → x ≤ k n t + 1 → G n t x = G (n + 1) t x)
    (hstart : ∀ n x, Region k n 0 x → G n 0 x = start x) :
    ∀ t n x, Region k n t x → G n t x = evolve t start x := by
  intro t
  induction t with
  | zero =>
    intro n x h
    exact hstart n x h
  | succ t ih =>
    intro n x h
    obtain ⟨p, hx, hleft⟩ := first_border k t x (hcover t x)
    have h1 : Region k p t (x - 1) := parents hx hleft (by omega) (by omega)
    have h2 : Region k p t x := parents hx hleft (by omega) (by omega)
    have h3 : Region k p t (x + 1) := parents hx hleft (by omega) (by omega)
    have h4 : Region k p (t + 1) x := child hmove hx hleft
    have hsame : G n (t + 1) x = G p (t + 1) x := agree hmono hagree h h4
    show G n (t + 1) x = step (evolve t start) x
    simp only [step]
    rw [hsame, hrule p t x h1 h2 h3 h4, ih p _ h1, ih p _ h2, ih p _ h3]

end Gluing

end Rule110
