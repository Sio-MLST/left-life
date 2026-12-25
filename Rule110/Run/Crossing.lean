import Rule110.Collisions.Instances
import Rule110.Ether.Residue

namespace Rule110

namespace Crossing

def Border (k : Nat → Int) : Prop := ∀ t, k t - 1 ≤ k (t + 1) ∧ k (t + 1) ≤ k t + 1

theorem splice (x y : Row) (k : Nat → Int) (hk : Border k)
    (h : ∀ t i, k t ≤ i → i ≤ k t + 1 → evolve t x i = evolve t y i) :
    ∀ t i, evolve t (fun j => if j ≤ k 0 then x j else y j) i = if i ≤ k t then evolve t x i else evolve t y i := by
  intro t
  induction t with
  | zero => intro i; rfl
  | succ t ih =>
    intro i
    have hl : ∀ j, j ≤ k t + 1 → evolve t (fun j => if j ≤ k 0 then x j else y j) j = evolve t x j := by
      intro j hj
      rw [ih j]
      split
      · rfl
      · exact (h t j (by omega) hj).symm
    have hr : ∀ j, k t ≤ j → evolve t (fun j => if j ≤ k 0 then x j else y j) j = evolve t y j := by
      intro j hj
      rw [ih j]
      split
      · exact h t j hj (by omega)
      · rfl
    have sl : i ≤ k t → evolve (t + 1) (fun j => if j ≤ k 0 then x j else y j) i = evolve (t + 1) x i := by
      intro hi
      show step _ i = step _ i
      simp only [step]
      rw [hl (i - 1) (by omega), hl i (by omega), hl (i + 1) (by omega)]
    have sr : k t + 1 ≤ i → evolve (t + 1) (fun j => if j ≤ k 0 then x j else y j) i = evolve (t + 1) y i := by
      intro hi
      show step _ i = step _ i
      simp only [step]
      rw [hr (i - 1) (by omega), hr i (by omega), hr (i + 1) (by omega)]
    have hk' := hk t
    split
    · by_cases hi : i ≤ k t
      · exact sl hi
      · rw [sr (by omega)]
        exact (h (t + 1) i (by omega) (by omega)).symm
    · by_cases hi : k t + 1 ≤ i
      · exact sr hi
      · rw [sl (by omega)]
        exact h (t + 1) i (by omega) (by omega)

end Crossing

end Rule110
