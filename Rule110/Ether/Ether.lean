import Rule110.Rule.Table

namespace Rule110

def etherWord : List Bool :=
  [false, false, false, true, false, false, true, true, false, true, true, true, true, true]

def etherCell (k : Nat) : Bool := etherWord.getD (k % 14) false

def etherRow : Row := fun i => etherCell (i % 14).toNat

theorem etherRow_add (i : Int) (d : Nat) : etherRow (i + d) = etherCell ((i % 14).toNat + d) := by
  unfold etherRow etherCell
  congr 1
  omega

theorem etherCell_step : ∀ k < 14,
    table (etherCell k) (etherCell (k + 1)) (etherCell (k + 2)) = etherCell (k + 5) := by
  decide

theorem step_etherRow (i : Int) : step etherRow i = etherRow (i + 4) := by
  have h0 := etherRow_add (i - 1) 0
  have h1 := etherRow_add (i - 1) 1
  have h2 := etherRow_add (i - 1) 2
  have h5 := etherRow_add (i - 1) 5
  rw [show i - 1 + ((0 : Nat) : Int) = i - 1 by omega] at h0
  rw [show i - 1 + ((1 : Nat) : Int) = i by omega] at h1
  rw [show i - 1 + ((2 : Nat) : Int) = i + 1 by omega] at h2
  rw [show i - 1 + ((5 : Nat) : Int) = i + 4 by omega] at h5
  simp only [step]
  rw [h0, h1, h2, h5, Nat.add_zero]
  exact etherCell_step _ (by omega)

theorem etherRow_period (i c : Int) (h : 14 ∣ c) : etherRow (i + c) = etherRow i := by
  unfold etherRow; congr 2; omega

theorem evolve_etherRow (t : Nat) (i : Int) : evolve t etherRow i = etherRow (i + 4 * t) := by
  induction t generalizing i with
  | zero => simp [evolve]
  | succ t ih =>
    show step (evolve t etherRow) i = _
    have : evolve t etherRow = fun j => etherRow (j + 4 * t) := funext ih
    rw [this]; simp only [step]
    have := step_etherRow (i + 4 * t)
    simp only [step] at this
    rw [show i - 1 + 4 * (t : Int) = i + 4 * t - 1 by omega,
      show i + 1 + 4 * (t : Int) = i + 4 * t + 1 by omega, this]
    congr 1; push_cast; omega

theorem etherCell_primitive : ∀ c < 14, (∀ k < 14, etherCell (k + c) = etherCell k) → c = 0 := by
  decide +kernel

theorem etherRow_nat (n : Nat) : etherRow (n : Int) = etherCell n := by
  have := etherRow_add 0 n
  simp only [Int.zero_add] at this
  rw [this]; simp [etherCell]

theorem etherRow_shift_iff (c : Int) : (∀ i, etherRow (i + c) = etherRow i) ↔ 14 ∣ c := by
  constructor
  · intro h
    have hc := etherCell_primitive (c % 14).toNat (by omega) (fun k _ => by
      have hk := h k
      have e : etherRow ((k : Int) + c) = etherRow (((k + (c % 14).toNat : Nat)) : Int) := by
        rw [show (((k + (c % 14).toNat : Nat)) : Int) = (k : Int) + c + ((c % 14) - c) by omega]
        exact (etherRow_period _ _ (by omega)).symm
      rw [e, etherRow_nat, etherRow_nat] at hk
      exact hk)
    omega
  · intro h i; exact etherRow_period i c h

def EtherPeriod (t : Nat) (x : Int) : Prop :=
  ∀ s i, evolve (s + t) etherRow (i + x) = evolve s etherRow i

theorem etherPeriod_iff (t : Nat) (x : Int) : EtherPeriod t x ↔ 14 ∣ x + 4 * t := by
  unfold EtherPeriod
  simp only [evolve_etherRow]
  rw [← etherRow_shift_iff]
  constructor
  · intro h i
    have := h 0 i
    rwa [show i + x + 4 * ((0 + t : Nat) : Int) = i + (x + 4 * t) by push_cast; omega,
      show i + 4 * ((0 : Nat) : Int) = i by simp] at this
  · intro h s i
    rw [show i + x + 4 * ((s + t : Nat) : Int) = (i + 4 * s) + (x + 4 * t) by push_cast; omega]
    exact h _

theorem etherPeriodsAreAB (t : Nat) (x : Int) :
    EtherPeriod t x ↔ ∃ a b : Int, (t : Int) = 3 * a + 4 * b ∧ x = 2 * a - 2 * b := by
  rw [etherPeriod_iff]
  constructor
  · intro ⟨m, hm⟩
    exact ⟨(t + 2 * x) / 7, (t + 2 * x) / 7 - x / 2, by omega, by omega⟩
  · intro ⟨a, b, h1, h2⟩
    exact ⟨a + b, by omega⟩

end Rule110
