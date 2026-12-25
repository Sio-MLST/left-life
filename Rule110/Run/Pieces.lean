import Rule110.Claim

namespace Rule110

def Slot (k : Nat → Nat → Int) (n t : Nat) (x : Int) : Prop :=
  (∀ m, n = m + 1 → k m t < x) ∧ x ≤ k n t

def Touch (k : Nat → Nat → Int) (n t : Nat) (x : Int) : Prop :=
  ∃ s y, (s = t ∨ s + 1 = t ∨ s = t + 1) ∧ Slot k n s y ∧ x - 2 ≤ y ∧ y ≤ x + 2

namespace Pieces

theorem owner (k : Nat → Nat → Int) (t : Nat) (x : Int) (h : ∃ n, x ≤ k n t) : ∃ n, Slot k n t x := by
  obtain ⟨N, hN⟩ := h
  induction N with
  | zero => exact ⟨0, fun m hm => by omega, hN⟩
  | succ N ih =>
    by_cases hx : x ≤ k N t
    · exact ih hx
    · refine ⟨N + 1, fun m hm => ?_, hN⟩
      have e : m = N := by omega
      subst e
      omega

theorem touch_self {k : Nat → Nat → Int} {n t : Nat} {x : Int} (h : Slot k n t x) : Touch k n t x :=
  ⟨t, x, Or.inl rfl, h, by omega, by omega⟩

theorem touch_before {k : Nat → Nat → Int} {n t : Nat} {x y : Int} (h : Slot k n (t + 1) x)
    (lo : x - 1 ≤ y) (hi : y ≤ x + 1) : Touch k n t y :=
  ⟨t + 1, x, Or.inr (Or.inr rfl), h, by omega, by omega⟩

end Pieces

open Pieces in
theorem eq_evolve_pieces (k : Nat → Nat → Int) (G : Nat → Nat → Int → Bool) (start : Row)
    (hcover : ∀ (t : Nat) (x : Int), ∃ n, x ≤ k n t)
    (hrule : ∀ n t x, Touch k n t x → G n (t + 1) x = table (G n t (x - 1)) (G n t x) (G n t (x + 1)))
    (hagree : ∀ n m t x, Touch k n t x → Touch k m t x → G n t x = G m t x)
    (hstart : ∀ n x, Touch k n 0 x → G n 0 x = start x) :
    ∀ t n x, Touch k n t x → G n t x = evolve t start x := by
  have owners : ∀ t n x, Slot k n t x → G n t x = evolve t start x := by
    intro t
    induction t with
    | zero => exact fun n x h => hstart n x (touch_self h)
    | succ t ih =>
      intro n x h
      have known : ∀ y, x - 1 ≤ y → y ≤ x + 1 → G n t y = evolve t start y := by
        intro y lo hi
        obtain ⟨q, hq⟩ := owner k t y (hcover t y)
        rw [hagree n q t y (touch_before h lo hi) (touch_self hq)]
        exact ih q y hq
      show G n (t + 1) x = step (evolve t start) x
      simp only [step]
      rw [hrule n t x (touch_before h (by omega) (by omega)), known _ (by omega) (by omega),
        known _ (by omega) (by omega), known _ (by omega) (by omega)]
  intro t n x h
  obtain ⟨p, hp⟩ := owner k t x (hcover t x)
  rw [hagree n p t x h (touch_self hp)]
  exact owners t p x hp

end Rule110
