import Rule110.Fast.PackedRow

namespace Rule110

def bitsAgree (u v lo hi : Nat) : Bool := ((u ^^^ v) >>> lo) % 2 ^ (hi - lo) == 0

theorem bitsAgree_testBit {u v lo hi : Nat} (h : bitsAgree u v lo hi = true) (k : Nat)
    (h1 : lo ≤ k) (h2 : k < hi) : u.testBit k = v.testBit k := by
  simp only [bitsAgree, beq_iff_eq] at h
  have := congrArg (fun m => m.testBit (k - lo)) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit,
    show k - lo < hi - lo by omega, decide_true, Bool.true_and, show lo + (k - lo) = k by omega,
    Nat.testBit_xor] at this
  revert this; cases u.testBit k <;> cases v.testBit k <;> simp

theorem evolve_of_check {x : Row} {a : Int} {w n t target lo hi : Nat} (hn : hi ≤ n) (h : Holds x a w lo hi)
    (hc : bitsAgree (bitRun n t w) target (lo + t) (hi - t) = true) :
    Holds (evolve t x) a target (lo + t) (hi - t) := by
  intro k h1 h2
  rw [bitRun_sound hn h t k h1 h2, bitsAgree_testBit hc k h1 h2]

theorem bitsOf_lt (x : Row) (a : Int) (n : Nat) : bitsOf x a n < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [bitsOf_testBit]; simp; omega

end Rule110
