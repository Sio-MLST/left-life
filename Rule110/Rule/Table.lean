import Rule110.Claim

namespace Rule110

theorem step_white {x : Row} {i : Int} (h : x i = false) : step x i = x (i + 1) := by
  simp only [step, h]; cases x (i - 1) <;> cases x (i + 1) <;> rfl

theorem step_black {x : Row} {i : Int} (h : x i = true) : step x i = !(x (i - 1) && x (i + 1)) := by
  simp only [step, h]; cases x (i - 1) <;> cases x (i + 1) <;> rfl

end Rule110
