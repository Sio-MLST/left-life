import Rule110.Rule.Table

namespace Rule110

def shiftRow (x : Row) (d : Int) : Row := fun i => x (i - d)

theorem step_shift (x : Row) (d : Int) : step (shiftRow x d) = shiftRow (step x) d := by
  funext i
  simp only [step, shiftRow, show i - 1 - d = i - d - 1 by omega, show i + 1 - d = i - d + 1 by omega]

theorem evolve_shift (t : Nat) (x : Row) (d : Int) :
    evolve t (shiftRow x d) = shiftRow (evolve t x) d := by
  induction t with
  | zero => rfl
  | succ t ih => show step _ = shiftRow (step _) d; rw [ih, step_shift]

theorem evolve_add (s t : Nat) (x : Row) : evolve (s + t) x = evolve s (evolve t x) := by
  induction s with
  | zero => simp [evolve]
  | succ s ih => rw [Nat.add_right_comm]; show step _ = step _; rw [ih]

end Rule110
