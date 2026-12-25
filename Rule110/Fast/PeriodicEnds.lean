import Rule110.Fast.PeriodicRow

namespace Rule110

structure Back where
  p : Nat
  w : Nat
  o : Int

def Back.row (b : Back) : Row := cyc b.p b.w b.o

def Back.step (b : Back) : Back := ⟨b.p, ringStep b.p b.w, b.o⟩

def Back.norm (b : Back) : Back := ⟨b.p, rot b.p b.w b.o, 0⟩

theorem Back.step_row (b : Back) (hp : 0 < b.p) (i : Int) : Rule110.step b.row i = b.step.row i :=
  step_cyc b.p b.w b.o hp i

theorem Back.norm_row (b : Back) (hp : 0 < b.p) : b.norm.row = b.row := cyc_rot b.p b.w b.o hp

structure Config where
  left : Back
  right : Back
  a : Int
  n : Nat
  w : Nat

def Config.row (c : Config) : Row := fun i =>
  if i < c.a then c.left.row i
  else if i < c.a + c.n then c.w.testBit (i - c.a).toNat
  else c.right.row i

theorem Config.row_left (c : Config) {i : Int} (h : i < c.a) : c.row i = c.left.row i := by
  simp [Config.row, h]

theorem Config.row_mid (c : Config) {i : Int} (h1 : c.a ≤ i) (h2 : i < c.a + c.n) :
    c.row i = c.w.testBit (i - c.a).toNat := by
  simp [Config.row, show ¬ i < c.a by omega, h2]

theorem Config.row_right (c : Config) {i : Int} (h : c.a + c.n ≤ i) : c.row i = c.right.row i := by
  simp [Config.row, show ¬ i < c.a by omega, show ¬ i < c.a + c.n by omega]

def bitAt (b : Bool) (s : Nat) : Nat := if b then 2 ^ s else 0

theorem bitAt_testBit (b : Bool) (s k : Nat) : (bitAt b s).testBit k = (b && decide (s = k)) := by
  cases b <;> simp [bitAt, Nat.testBit_two_pow]

def Config.pad (c : Config) : Nat :=
  bitAt (c.left.row (c.a - 2)) 0 ||| bitAt (c.left.row (c.a - 1)) 1 ||| ((c.w % 2 ^ c.n) <<< 2) |||
    bitAt (c.right.row (c.a + c.n)) (c.n + 2) ||| bitAt (c.right.row (c.a + c.n + 1)) (c.n + 3)

theorem Config.pad_holds (c : Config) : Holds c.row (c.a - 2) c.pad 0 (c.n + 4) := by
  intro k _ hk
  simp only [Config.pad, Nat.testBit_or, bitAt_testBit, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  rcases (show k = 0 ∨ k = 1 ∨ (2 ≤ k ∧ k < c.n + 2) ∨ k = c.n + 2 ∨ k = c.n + 3 by omega)
    with h | h | h | h | h
  · subst h
    rw [c.row_left (by omega), show c.a - 2 + ((0 : Nat) : Int) = c.a - 2 by omega]
    simp
  · subst h
    rw [c.row_left (by omega), show c.a - 2 + ((1 : Nat) : Int) = c.a - 1 by omega]
    simp
  · rw [c.row_mid (by omega) (by omega), show (c.a - 2 + (k : Int) - c.a).toNat = k - 2 by omega]
    have e1 : decide (0 = k) = false := by simp; omega
    have e2 : decide (1 = k) = false := by simp; omega
    have e3 : decide (c.n + 2 = k) = false := by simp; omega
    have e4 : decide (c.n + 3 = k) = false := by simp; omega
    have e5 : decide (k ≥ 2) = true := by simp; omega
    have e6 : decide (k - 2 < c.n) = true := by simp; omega
    simp only [e1, e2, e3, e4, e5, e6, Bool.and_false, Bool.false_or, Bool.or_false, Bool.true_and]
  · subst h
    rw [c.row_right (by omega), show c.a - 2 + ((c.n + 2 : Nat) : Int) = c.a + c.n by omega]
    simp [show ¬ (c.n < c.n) by omega]
  · subst h
    rw [c.row_right (by omega), show c.a - 2 + ((c.n + 3 : Nat) : Int) = c.a + c.n + 1 by omega]
    simp [show ¬ (c.n + 1 < c.n) by omega]

def Config.step (c : Config) : Config :=
  ⟨c.left.step, c.right.step, c.a - 1, c.n + 2, (bitStep (c.n + 4) c.pad >>> 1) % 2 ^ (c.n + 2)⟩

def Config.Good (c : Config) : Prop := 0 < c.left.p ∧ 0 < c.right.p

theorem Config.step_good {c : Config} (h : c.Good) : c.step.Good := h

theorem Config.step_row (c : Config) (hc : c.Good) : c.step.row = Rule110.step c.row := by
  funext i
  by_cases h1 : i < c.a - 1
  · rw [Config.row_left _ (show i < c.step.a from h1)]
    show c.left.step.row i = _
    rw [← Back.step_row _ hc.1]
    exact (step_congr (c.row_left (by omega)) (c.row_left (by omega)) (c.row_left (by omega))).symm
  by_cases h2 : i < c.a + c.n + 1
  · rw [Config.row_mid _ (show c.step.a ≤ i by simp [Config.step]; omega)
      (show i < c.step.a + c.step.n by simp [Config.step]; omega)]
    have h := bitStep_sound (n := c.n + 4) (Nat.le_refl _) c.pad_holds (i - c.a + 2).toNat
      (by omega) (by omega)
    rw [show c.a - 2 + (((i - c.a + 2).toNat : Nat) : Int) = i by omega] at h
    rw [h]
    simp only [Config.step, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    rw [decide_eq_true (show (i - (c.a - 1)).toNat < c.n + 2 by omega), Bool.true_and]
    congr 1
    omega
  · rw [Config.row_right _ (show c.step.a + c.step.n ≤ i by simp [Config.step]; omega)]
    show c.right.step.row i = _
    rw [← Back.step_row _ hc.2]
    exact (step_congr (c.row_right (by omega)) (c.row_right (by omega)) (c.row_right (by omega))).symm

def Config.run : Nat → Config → Config
  | 0, c => c
  | t + 1, c => (Config.run t c).step

theorem Config.run_good (c : Config) (hc : c.Good) : ∀ t, (c.run t).Good
  | 0 => hc
  | t + 1 => Config.step_good (Config.run_good c hc t)

theorem Config.run_row (c : Config) (hc : c.Good) : ∀ t, (c.run t).row = evolve t c.row
  | 0 => rfl
  | t + 1 => by
    show (c.run t).step.row = Rule110.step (evolve t c.row)
    rw [Config.step_row _ (c.run_good hc t), Config.run_row c hc t]

def Config.dropLeft (c : Config) : Config := ⟨c.left, c.right, c.a + 1, c.n - 1, c.w >>> 1⟩

def Config.dropRight (c : Config) : Config := ⟨c.left, c.right, c.a, c.n - 1, c.w⟩

theorem Config.dropLeft_row (c : Config) (h : 0 < c.n) (hb : c.w.testBit 0 = c.left.row c.a) :
    c.dropLeft.row = c.row := by
  funext i
  by_cases h1 : i < c.a
  · rw [Config.row_left _ (show i < c.dropLeft.a by simp [Config.dropLeft]; omega), c.row_left h1]; rfl
  by_cases h2 : i = c.a
  · subst h2
    rw [Config.row_left _ (show c.a < c.dropLeft.a by simp [Config.dropLeft]; omega),
      c.row_mid (Int.le_refl _) (by omega), Int.sub_self, Int.toNat_zero, hb]; rfl
  by_cases h3 : i < c.a + c.n
  · rw [Config.row_mid _ (show c.dropLeft.a ≤ i by simp [Config.dropLeft]; omega)
      (show i < c.dropLeft.a + c.dropLeft.n by simp [Config.dropLeft]; omega),
      c.row_mid (by omega) h3]
    simp only [Config.dropLeft, Nat.testBit_shiftRight]
    congr 1
    omega
  · rw [Config.row_right _ (show c.dropLeft.a + c.dropLeft.n ≤ i by simp [Config.dropLeft]; omega),
      c.row_right (by omega)]; rfl

theorem Config.dropRight_row (c : Config) (h : 0 < c.n)
    (hb : c.w.testBit (c.n - 1) = c.right.row (c.a + c.n - 1)) : c.dropRight.row = c.row := by
  funext i
  by_cases h1 : i < c.a
  · rw [Config.row_left _ (show i < c.dropRight.a from h1), c.row_left h1]; rfl
  by_cases h3 : i < c.a + c.n - 1
  · rw [Config.row_mid _ (show c.dropRight.a ≤ i by simp [Config.dropRight]; omega)
      (show i < c.dropRight.a + c.dropRight.n by simp [Config.dropRight]; omega),
      c.row_mid (by omega) (by omega)]; rfl
  by_cases h2 : i = c.a + c.n - 1
  · subst h2
    rw [Config.row_right _ (show c.dropRight.a + c.dropRight.n ≤ c.a + c.n - 1 by
      simp [Config.dropRight]; omega), c.row_mid (by omega) (by omega),
      show (c.a + c.n - 1 - c.a).toNat = c.n - 1 by omega, hb]; rfl
  · rw [Config.row_right _ (show c.dropRight.a + c.dropRight.n ≤ i by simp [Config.dropRight]; omega),
      c.row_right (by omega)]; rfl

def Config.trim : Nat → Config → Config
  | 0, c => c
  | f + 1, c =>
    if 0 < c.n ∧ c.w.testBit 0 = c.left.row c.a then Config.trim f c.dropLeft
    else if 0 < c.n ∧ c.w.testBit (c.n - 1) = c.right.row (c.a + c.n - 1) then Config.trim f c.dropRight
    else c

theorem Config.trim_row : ∀ (f : Nat) (c : Config), (Config.trim f c).row = c.row
  | 0, _ => rfl
  | f + 1, c => by
    unfold Config.trim
    split
    · rename_i h; rw [Config.trim_row f, c.dropLeft_row h.1 h.2]
    · split
      · rename_i _ h; rw [Config.trim_row f, c.dropRight_row h.1 h.2]
      · rfl

theorem Config.trim_good : ∀ (f : Nat) (c : Config), c.Good → (Config.trim f c).Good
  | 0, _, h => h
  | f + 1, c, h => by
    unfold Config.trim
    split
    · exact Config.trim_good f _ h
    · split
      · exact Config.trim_good f _ h
      · exact h

def Config.tidy (c : Config) : Config := Config.trim c.n c

def Config.norm (c : Config) : Config := ⟨c.left.norm, c.right.norm, c.a, c.n, c.w % 2 ^ c.n⟩

theorem Config.norm_row (c : Config) (hc : c.Good) : c.norm.row = c.row := by
  funext i
  by_cases h1 : i < c.a
  · rw [Config.row_left _ (show i < c.norm.a from h1), c.row_left h1]
    show c.left.norm.row i = _
    rw [Back.norm_row _ hc.1]
  by_cases h2 : i < c.a + c.n
  · rw [Config.row_mid _ (show c.norm.a ≤ i by simp [Config.norm]; omega) (show i < c.norm.a + c.norm.n from h2),
      c.row_mid (by omega) h2]
    simp only [Config.norm, Nat.testBit_mod_two_pow]
    rw [decide_eq_true (show (i - c.a).toNat < c.n by omega), Bool.true_and]
  · rw [Config.row_right _ (show c.norm.a + c.norm.n ≤ i by simp [Config.norm]; omega), c.row_right (by omega)]
    show c.right.norm.row i = _
    rw [Back.norm_row _ hc.2]

def Config.shift (d : Int) (c : Config) : Config :=
  ⟨⟨c.left.p, c.left.w, c.left.o + d⟩, ⟨c.right.p, c.right.w, c.right.o + d⟩, c.a + d, c.n, c.w⟩

theorem Config.shift_row (c : Config) (d i : Int) : (c.shift d).row i = c.row (i - d) := by
  simp only [Config.row, Config.shift, Back.row, cyc]
  rw [show i - (c.left.o + d) = i - d - c.left.o by omega, show i - (c.right.o + d) = i - d - c.right.o by omega,
    show i - (c.a + d) = i - d - c.a by omega]
  by_cases h1 : i < c.a + d
  · simp [h1, show i - d < c.a by omega]
  · by_cases h2 : i < c.a + d + c.n
    · simp [h1, h2, show ¬ i - d < c.a by omega, show i - d < c.a + c.n by omega]
    · simp [h1, h2, show ¬ i - d < c.a by omega, show ¬ i - d < c.a + c.n by omega]

def Back.same (b e : Back) : Bool := b.p == e.p && b.w == e.w && b.o == e.o

def Config.same (c d : Config) : Bool :=
  c.left.same d.left && c.right.same d.right && c.a == d.a && c.n == d.n && c.w == d.w

theorem Config.same_row {c d : Config} (h : c.same d = true) : c.row = d.row := by
  simp only [Config.same, Back.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨⟨h4, h5⟩, h6⟩⟩, h7⟩, h8⟩, h9⟩ := h
  cases c; cases d
  rename_i l r a n w l' r' a' n' w'
  cases l; cases r; cases l'; cases r'
  simp_all

def Config.equiv (c d : Config) : Bool := c.tidy.norm.same d.tidy.norm

theorem Config.equiv_row {c d : Config} (hc : c.Good) (hd : d.Good) (h : c.equiv d = true) :
    c.row = d.row := by
  have := Config.same_row h
  rw [Config.norm_row c.tidy (Config.trim_good _ _ hc), Config.norm_row d.tidy (Config.trim_good _ _ hd)] at this
  unfold Config.tidy at this
  rwa [Config.trim_row, Config.trim_row] at this

def Config.returns (c : Config) (t : Nat) (d : Int) : Bool := (c.run t).equiv (c.shift d)

theorem Config.returns_sound {c : Config} (hc : c.Good) {t : Nat} {d : Int} (h : c.returns t d = true) :
    ∀ i, evolve t c.row i = c.row (i - d) := by
  intro i
  have := Config.equiv_row (c.run_good hc t) (show (c.shift d).Good from hc)
    (show (c.run t).equiv (c.shift d) = true from h)
  rw [Config.run_row c hc t] at this
  rw [this, Config.shift_row]

end Rule110
