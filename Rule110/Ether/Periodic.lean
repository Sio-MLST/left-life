import Rule110.Fast.CompareRows
import Rule110.Rule.Translation
import Rule110.Rule.LightCone
import Rule110.Ether.Ether

namespace Rule110

def etherAt (p : Int) : Row := fun i => etherRow (i + p)

theorem evolve_etherAt (t : Nat) (p i : Int) : evolve t (etherAt p) i = etherRow (i + p + 4 * t) := by
  have : etherAt p = shiftRow etherRow (-p) := by funext j; simp [etherAt, shiftRow]
  rw [this, evolve_shift]; simp only [shiftRow, evolve_etherRow]; congr 1; omega

theorem evolve_agree_left {x y : Row} {L : Int} (h : ∀ i, i < L → x i = y i) (t : Nat) :
    ∀ i, i < L - t → evolve t x i = evolve t y i := by
  intro i hi
  have := evolve_agreeOn (lo := i - t) (hi := L) (fun j _ hj => h j hj) t
  exact this i (by omega) (by omega)

theorem evolve_agree_right {x y : Row} {R : Int} (h : ∀ i, R ≤ i → x i = y i) (t : Nat) :
    ∀ i, R + t ≤ i → evolve t x i = evolve t y i := by
  intro i hi
  have := evolve_agreeOn (lo := R) (hi := i + t + 1) (fun j hj _ => h j hj) t
  exact this i (by omega) (by omega)

theorem period_of_check (x : Row) (L R pl pr : Int) (T m : Nat) (d : Int)
    (hL : ∀ i, i < L → x i = etherRow (i + pl)) (hR : ∀ i, R ≤ i → x i = etherRow (i + pr))
    (he : 14 ∣ d + 4 * T) (hm1 : 2 * (T : Int) + d < m) (hm2 : 2 * (T : Int) - d < m) (hLR : L ≤ R)
    (hc : bitsAgree (bitRun ((R - L).toNat + 2 * m) T (bitsOf x (L - m) ((R - L).toNat + 2 * m)))
            (bitsOf (shiftRow x d) (L - m) ((R - L).toNat + 2 * m)) (0 + T) ((R - L).toNat + 2 * m - T) = true) :
    evolve T x = shiftRow x d := by
  funext i
  have hper : ∀ j : Int, etherRow (j + d + 4 * T) = etherRow j := by
    intro j; have := etherRow_period j (d + 4 * T) he; rw [← this]; congr 1; omega
  by_cases h1 : i < L - m + T
  · rw [evolve_agree_left (y := etherAt pl) hL T i (by omega), evolve_etherAt]
    simp only [shiftRow]; rw [hL (i - d) (by omega)]
    have := hper (i - d + pl); rw [← this]; congr 1; omega
  by_cases h2 : R + m - T ≤ i
  · rw [evolve_agree_right (y := etherAt pr) (fun j hj => hR j hj) T i (by omega), evolve_etherAt]
    simp only [shiftRow]; rw [hR (i - d) (by omega)]
    have := hper (i - d + pr); rw [← this]; congr 1; omega
  · have hw := evolve_of_check (Nat.le_refl _) (holds_bitsOf x (L - m) _) hc
    have := hw (i - (L - m)).toNat (by omega) (by omega)
    rw [show L - m + ((i - (L - m)).toNat : Int) = i by omega] at this
    rw [this, bitsOf_testBit]
    simp only [show (i - (L - m)).toNat < (R - L).toNat + 2 * m by omega, decide_true, Bool.true_and,
      show L - m + ((i - (L - m)).toNat : Int) = i by omega]

end Rule110

namespace Rule110

def gliderRow (core k : Nat) (pl pr : Int) : Row := fun i =>
  if i < 0 then etherRow (i + pl) else if i < k then core.testBit i.toNat else etherRow (i + pr)

theorem gliderRow_period (core k : Nat) (pl pr : Int) (T m : Nat) (d : Int)
    (he : 14 ∣ d + 4 * T) (hm1 : 2 * (T : Int) + d < m) (hm2 : 2 * (T : Int) - d < m)
    (hc : bitsAgree (bitRun (k + 2 * m) T (bitsOf (gliderRow core k pl pr) (-m) (k + 2 * m)))
            (bitsOf (shiftRow (gliderRow core k pl pr) d) (-m) (k + 2 * m)) (0 + T) (k + 2 * m - T) = true) :
    evolve T (gliderRow core k pl pr) = shiftRow (gliderRow core k pl pr) d :=
  period_of_check _ 0 k pl pr T m d (fun i h => by simp [gliderRow, h])
    (fun i h => by simp [gliderRow, show ¬ i < 0 by omega, show ¬ i < k by omega]) he hm1 hm2 (by omega)
    (by simpa using hc)

end Rule110

namespace Rule110

theorem evolve_eq_of_check (x y : Row) (L R pl pr : Int) (T m : Nat)
    (hL : ∀ i, i < L → x i = etherRow (i + pl)) (hR : ∀ i, R ≤ i → x i = etherRow (i + pr))
    (hL' : ∀ i, i < L → y i = etherRow (i + pl + 4 * T)) (hR' : ∀ i, R ≤ i → y i = etherRow (i + pr + 4 * T))
    (hm : 2 * T ≤ m) (hLR : L ≤ R)
    (hc : bitsAgree (bitRun ((R - L).toNat + 2 * m) T (bitsOf x (L - m) ((R - L).toNat + 2 * m)))
            (bitsOf y (L - m) ((R - L).toNat + 2 * m)) (0 + T) ((R - L).toNat + 2 * m - T) = true) :
    evolve T x = y := by
  funext i
  by_cases h1 : i < L - m + T
  · rw [evolve_agree_left (y := etherAt pl) hL T i (by omega), evolve_etherAt, hL' i (by omega)]
  by_cases h2 : R + m - T ≤ i
  · rw [evolve_agree_right (y := etherAt pr) (fun j hj => hR j hj) T i (by omega), evolve_etherAt,
      hR' i (by omega)]
  · have hw := evolve_of_check (Nat.le_refl _) (holds_bitsOf x (L - m) _) hc
    have := hw (i - (L - m)).toNat (by omega) (by omega)
    rw [show L - m + ((i - (L - m)).toNat : Int) = i by omega] at this
    rw [this, bitsOf_testBit]
    simp only [show (i - (L - m)).toNat < (R - L).toNat + 2 * m by omega, decide_true, Bool.true_and,
      show L - m + ((i - (L - m)).toNat : Int) = i by omega]

def placeRow (pl : Int) : List (Int × Nat × Nat × Int) → Row
  | [] => etherAt pl
  | (s, c, k, p) :: rest => fun i =>
      if i < s then etherRow (i + pl) else if i < s + k then c.testBit (i - s).toNat else placeRow p rest i

def rep14 (w : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => w ||| (rep14 w m <<< 14)

theorem rep14_testBit (w : Nat) (hw : w < 2 ^ 14) (m j : Nat) :
    (rep14 w m).testBit j = (decide (j < 14 * m) && w.testBit (j % 14)) := by
  induction m generalizing j with
  | zero => simp [rep14]
  | succ m ih =>
    simp only [rep14, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hj : j < 14
    · have e : j % 14 = j := Nat.mod_eq_of_lt hj
      rw [e]
      have h1 : decide (j < 14 * (m + 1)) = true := by simp; omega
      have h2 : decide (14 ≤ j) = false := by simp; omega
      rw [h1, h2]; cases w.testBit j <;> rfl
    · have hw' : w.testBit j = false := Nat.testBit_lt_two_pow (by
        calc w < 2 ^ 14 := hw
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega))
      rw [hw', ih]
      have : (j - 14) % 14 = j % 14 := by omega
      rw [this]
      have h2 : decide (14 ≤ j) = true := by simp; omega
      have h3 : decide (j - 14 < 14 * m) = decide (j < 14 * (m + 1)) := by
        simp only [decide_eq_decide]; omega
      rw [h2, h3]; simp

def etherBits (ph : Int) (n : Nat) : Nat := rep14 (bitsOf etherRow ph 14) (n / 14 + 1) % 2 ^ n

theorem etherBits_testBit (ph : Int) (n j : Nat) :
    (etherBits ph n).testBit j = (decide (j < n) && etherRow (ph + j)) := by
  unfold etherBits
  rw [Nat.testBit_mod_two_pow, rep14_testBit _ (bitsOf_lt _ _ _), bitsOf_testBit]
  have hp : etherRow (ph + ((j % 14 : Nat) : Int)) = etherRow (ph + j) := by
    have := etherRow_period (ph + ((j % 14 : Nat) : Int)) (((j / 14 : Nat) : Int) * 14) ⟨_, Int.mul_comm _ _⟩
    rw [← this]; congr 1; omega
  have hm : decide (j % 14 < 14) = true := by simp; omega
  by_cases h : j < n
  · have h1 : decide (j < 14 * (n / 14 + 1)) = true := by simp; omega
    simp only [h, decide_true, Bool.true_and, h1, hm, hp]
  · simp [h]

def placeBits (pl : Int) : List (Int × Nat × Nat × Int) → Int → Nat → Nat
  | [], a, n => etherBits (a + pl) n
  | (s, c, k, p) :: rest, a, n =>
    let m := min n (s - a).toNat
    let lo := (a - s).toNat
    let kc := min (n - m) (k - lo)
    etherBits (a + pl) m ||| (((c >>> lo) % 2 ^ kc) <<< m) ||| (placeBits p rest (a + (m + kc : Nat)) (n - m - kc) <<< (m + kc))

theorem placeBits_testBit (pl : Int) (ps : List (Int × Nat × Nat × Int)) (a : Int) (n j : Nat) :
    (placeBits pl ps a n).testBit j = (decide (j < n) && placeRow pl ps (a + j)) := by
  induction ps generalizing pl a n j with
  | nil =>
    simp only [placeBits, placeRow, etherAt, etherBits_testBit]
    rw [show a + pl + (j : Int) = a + j + pl by omega]
  | cons q rest ih =>
    obtain ⟨s, c, k, p⟩ := q
    simp only [placeBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      etherBits_testBit, ih, placeRow]
    generalize hm : min n (s - a).toNat = m
    generalize hkc : min (n - m) (k - (a - s).toNat) = kc
    by_cases hA : j < m
    · have e1 : decide (m ≤ j) = false := by simp; omega
      have e2 : decide (m + kc ≤ j) = false := by simp; omega
      have e3 : decide (j < n) = true := by simp; omega
      have e4 : (a + (j : Int) < s) := by omega
      simp only [hA, decide_true, Bool.true_and, e1, e2, e3, Bool.false_and, Bool.or_false, e4, ite_true]
      rw [show a + pl + (j : Int) = a + j + pl by omega]
    · by_cases hB : j < m + kc
      · have e1 : decide (m ≤ j) = true := by simp; omega
        have e2 : decide (m + kc ≤ j) = false := by simp; omega
        have e3 : decide (j < n) = true := by simp; omega
        have e5 : decide (j - m < kc) = true := by simp; omega
        have e4 : ¬ (a + (j : Int) < s) := by omega
        have e6 : a + (j : Int) < s + k := by omega
        have e7 : (a - s).toNat + (j - m) = (a + j - s).toNat := by omega
        simp only [hA, decide_false, Bool.false_and, e1, e2, e3, e5, Bool.true_and, Bool.or_false, Bool.false_or,
          e4, e6, ite_false, ite_true, e7]
      · have e1 : decide (m ≤ j) = true := by simp; omega
        have e2 : decide (m + kc ≤ j) = true := by simp; omega
        have e5 : decide (j - m < kc) = false := by simp; omega
        simp only [hA, decide_false, Bool.false_and, e1, e2, e5, Bool.true_and, Bool.false_or]
        by_cases hn : j < n
        · have e3 : decide (j < n) = true := by simp; omega
          have e8 : decide (j - (m + kc) < n - m - kc) = true := by simp; omega
          have e4 : ¬ (a + (j : Int) < s) := by omega
          have e6 : ¬ (a + (j : Int) < s + k) := by omega
          rw [e3, e8]; simp only [Bool.true_and, e4, e6, ite_false]
          congr 1; omega
        · have e3 : decide (j < n) = false := by simp; omega
          have e8 : decide (j - (m + kc) < n - m - kc) = false := by simp; omega
          rw [e3, e8]; rfl

theorem bitsOf_placeRow (pl : Int) (ps : List (Int × Nat × Nat × Int)) (a : Int) (n : Nat) :
    bitsOf (placeRow pl ps) a n = placeBits pl ps a n := by
  apply Nat.eq_of_testBit_eq; intro j; rw [bitsOf_testBit, placeBits_testBit]

end Rule110

namespace Rule110

theorem etherRow_congr {a b : Int} (h : (a - b) % 14 = 0) : etherRow a = etherRow b := by
  have := etherRow_period b (a - b) (Int.dvd_of_emod_eq_zero h)
  rw [← this]; congr 1; omega

end Rule110
