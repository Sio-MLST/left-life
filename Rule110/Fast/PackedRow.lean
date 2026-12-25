import Rule110.Rule.Table

namespace Rule110

def bitStep (n w : Nat) : Nat :=
  ((w ||| (w >>> 1)) ^^^ ((w <<< 1) &&& w &&& (w >>> 1))) % 2 ^ n

def bitRun (n : Nat) : Nat → Nat → Nat
  | 0, w => w
  | t + 1, w => bitStep n (bitRun n t w)

def bitTrace (n : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | m + 1, w => w :: bitTrace n m (bitStep n w)

theorem bitRun_succ' (n t w : Nat) : bitRun n t (bitStep n w) = bitRun n (t + 1) w := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [bitRun, ih]

theorem bitTrace_get (n m w s : Nat) (hs : s < m) : (bitTrace n m w)[s]? = some (bitRun n s w) := by
  induction m generalizing w s with
  | zero => omega
  | succ m ih =>
    cases s with
    | zero => rfl
    | succ s => simp only [bitTrace, List.getElem?_cons_succ]; rw [ih _ _ (by omega), bitRun_succ']

def cachedRun (L : List Nat) (n w : Nat) : Nat → Nat := fun s => (L[s]?).getD (bitRun n s w)

theorem bitTrace_length (n m w : Nat) : (bitTrace n m w).length = m := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih => simp [bitTrace, ih]

theorem cachedRun_eq {L : List Nat} {n m w : Nat} (h : L = bitTrace n m w) :
    cachedRun L n w = fun s => bitRun n s w := by
  funext s; subst h; unfold cachedRun
  by_cases hs : s < m
  · rw [bitTrace_get n m w s hs]; rfl
  · rw [List.getElem?_eq_none (by rw [bitTrace_length]; omega)]; rfl

def Holds (x : Row) (a : Int) (w lo hi : Nat) : Prop :=
  ∀ k : Nat, lo ≤ k → k < hi → x (a + k) = w.testBit k

theorem bitStep_testBit (n w k : Nat) (h1 : 1 ≤ k) (h2 : k < n) :
    (bitStep n w).testBit k = table (w.testBit (k - 1)) (w.testBit k) (w.testBit (k + 1)) := by
  simp only [bitStep, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, h2, decide_true, Bool.true_and,
    show k ≥ 1 from h1, Nat.add_comm 1 k]
  cases w.testBit k <;> cases w.testBit (k - 1) <;> cases w.testBit (k + 1) <;> rfl

theorem bitStep_sound {x : Row} {a : Int} {w n lo hi : Nat} (hn : hi ≤ n) (h : Holds x a w lo hi) :
    Holds (step x) a (bitStep n w) (lo + 1) (hi - 1) := by
  intro k h1 h2
  rw [bitStep_testBit n w k (by omega) (by omega)]
  have e0 := h k (by omega) (by omega)
  have em := h (k - 1) (by omega) (by omega)
  have ep := h (k + 1) (by omega) (by omega)
  simp only [show a + ((k - 1 : Nat) : Int) = a + k - 1 by omega,
    show a + ((k + 1 : Nat) : Int) = a + k + 1 by omega] at em ep
  simp only [step, e0, em, ep]

theorem bitRun_sound {x : Row} {a : Int} {w n lo hi : Nat} (hn : hi ≤ n) (h : Holds x a w lo hi) (t : Nat) :
    Holds (evolve t x) a (bitRun n t w) (lo + t) (hi - t) := by
  induction t with
  | zero => simpa [evolve, bitRun] using h
  | succ t ih =>
    have := bitStep_sound (Nat.le_trans (Nat.sub_le hi t) hn) ih
    intro k h1 h2
    exact this k (by omega) (by omega)

def bitsOf (x : Row) (a : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsOf x a n ||| (if x (a + n) then 2 ^ n else 0)

theorem bitsOf_testBit (x : Row) (a : Int) (n k : Nat) :
    (bitsOf x a n).testBit k = (decide (k < n) && x (a + k)) := by
  induction n with
  | zero => simp [bitsOf]
  | succ n ih =>
    simp only [bitsOf, Nat.testBit_or, ih]
    by_cases hk : k = n
    · subst hk; cases x (a + k) <;> simp [Nat.testBit_two_pow_self]
    · have : (if x (a + n) then 2 ^ n else 0).testBit k = false := by
        split <;> simp [Ne.symm hk]
      rw [this]; by_cases h : k < n <;> simp [h] <;> omega

theorem holds_bitsOf (x : Row) (a : Int) (n : Nat) : Holds x a (bitsOf x a n) 0 n := by
  intro k _ hk; simp [bitsOf_testBit, hk]

theorem step_congr {x y : Row} {i : Int} (h0 : x (i - 1) = y (i - 1)) (h1 : x i = y i)
    (h2 : x (i + 1) = y (i + 1)) : step x i = step y i := by
  simp only [step, h0, h1, h2]

end Rule110
