import Rule110.Fast.PackedRow

namespace Rule110

def cyc (p w : Nat) (o : Int) : Row := fun i => w.testBit ((i - o) % p).toNat

def triple (p w : Nat) : Nat :=
  (w % 2 ^ p) ||| ((w % 2 ^ p) <<< p) ||| ((w % 2 ^ p) <<< (2 * p))

theorem triple_testBit (p w k : Nat) (hk : k < 3 * p) : (triple p w).testBit k = w.testBit (k % p) := by
  simp only [triple, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  by_cases h1 : k < p
  · have e : k % p = k := Nat.mod_eq_of_lt h1
    have a1 : ¬ k ≥ p := by omega
    have a2 : ¬ k ≥ 2 * p := by omega
    rw [e]; simp [h1, a1, a2]
  · by_cases h2 : k < 2 * p
    · have e : k % p = k - p := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have a1 : k ≥ p := by omega
      have a2 : ¬ k ≥ 2 * p := by omega
      have a3 : k - p < p := by omega
      rw [e]; simp [h1, a1, a2, a3]
    · have e : k % p = k - 2 * p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have a1 : k ≥ p := by omega
      have a2 : k ≥ 2 * p := by omega
      have a3 : ¬ k - p < p := by omega
      have a4 : k - 2 * p < p := by omega
      rw [e]; simp [h1, a1, a2, a3, a4]

def ringStep (p w : Nat) : Nat := (bitStep (3 * p) (triple p w) >>> p) % 2 ^ p

theorem natCast_emod_toNat (k p : Nat) : ((k : Int) % (p : Int)).toNat = k % p := by
  rw [← Int.natCast_emod, Int.toNat_natCast]

theorem cyc_holds (p w : Nat) (o : Int) (i : Int) :
    Holds (cyc p w o) (i - (i - o) % p - p) (triple p w) 0 (3 * p) := by
  intro k _ hk
  rw [triple_testBit p w k hk]
  show w.testBit ((i - (i - o) % p - p + k - o) % p).toNat = _
  have hq := Int.mul_ediv_add_emod (i - o) p
  have e : i - (i - o) % p - p + k - o = (k : Int) + (p : Int) * ((i - o) / p - 1) := by
    rw [Int.mul_sub, Int.mul_one]; omega
  rw [e, Int.add_mul_emod_self_left, natCast_emod_toNat]

theorem step_cyc (p w : Nat) (o : Int) (hp : 0 < p) (i : Int) :
    step (cyc p w o) i = cyc p (ringStep p w) o i := by
  have h := bitStep_sound (n := 3 * p) (Nat.le_refl _) (cyc_holds p w o i)
  have hr0 : 0 ≤ (i - o) % p := Int.emod_nonneg _ (by omega)
  have hr1 : (i - o) % p < p := Int.emod_lt_of_pos _ (by omega)
  have := h (((i - o) % p).toNat + p) (by omega) (by omega)
  rw [show i - (i - o) % p - p + ((((i - o) % p).toNat + p : Nat) : Int) = i by omega] at this
  rw [this]
  simp only [cyc, ringStep, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  rw [decide_eq_true (show ((i - o) % p).toNat < p by omega), Bool.true_and, Nat.add_comm]

def rot (p w : Nat) (o : Int) : Nat := (triple p w >>> ((-o) % p).toNat) % 2 ^ p

theorem cyc_rot (p w : Nat) (o : Int) (hp : 0 < p) : cyc p (rot p w o) 0 = cyc p w o := by
  funext i
  simp only [cyc, rot, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Int.sub_zero]
  have h0 : 0 ≤ i % p := Int.emod_nonneg _ (by omega)
  have h1 : i % p < p := Int.emod_lt_of_pos _ (by omega)
  have g0 : 0 ≤ (-o) % p := Int.emod_nonneg _ (by omega)
  have g1 : (-o) % p < p := Int.emod_lt_of_pos _ (by omega)
  rw [decide_eq_true (show (i % p).toNat < p by omega), Bool.true_and, triple_testBit _ _ _ (by omega)]
  congr 1
  have key : ((((-o) % p).toNat + (i % p).toNat) % p : Nat) = ((i - o) % p : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg g0, Int.toNat_of_nonneg h0,
      Int.emod_add_emod, Int.add_emod_emod, show -o + i = i - o by omega]
  omega

theorem cyc_period (p w : Nat) (o : Int) (i : Int) : cyc p w o (i + p) = cyc p w o i := by
  simp only [cyc, show i + (p : Int) - o = (i - o) + (p : Int) * 1 by omega, Int.add_mul_emod_self_left]

end Rule110
