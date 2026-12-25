import Rule110.Rule.Table

namespace Rule110

def AgreeOn (x y : Row) (lo hi : Int) : Prop := ∀ i, lo ≤ i → i < hi → x i = y i

theorem step_agreeOn {x y : Row} {lo hi : Int} (h : AgreeOn x y lo hi) :
    AgreeOn (step x) (step y) (lo + 1) (hi - 1) := by
  intro i h1 h2
  simp only [step, h i (by omega) (by omega), h (i - 1) (by omega) (by omega), h (i + 1) (by omega) (by omega)]

theorem evolve_agreeOn {x y : Row} {lo hi : Int} (h : AgreeOn x y lo hi) (t : Nat) :
    AgreeOn (evolve t x) (evolve t y) (lo + t) (hi - t) := by
  induction t with
  | zero => simpa [evolve] using h
  | succ t ih =>
    have := step_agreeOn ih
    intro i h1 h2
    exact this i (by omega) (by omega)

end Rule110
