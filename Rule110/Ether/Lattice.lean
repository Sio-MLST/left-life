import Rule110.Ether.Ether
import Rule110.Fast.PackedRow

namespace Rule110

def upOf (t x : Int) : Int := (3 * x - 2 * t) / 14

def overOf (x : Int) : Int := x / 2

def OnLattice (t x : Int) : Prop := 14 ∣ x + 4 * t

theorem onLattice_iff (t : Nat) (x : Int) : OnLattice t x ↔ EtherPeriod t x := (etherPeriod_iff t x).symm

theorem lattice_decomp {t x : Int} (h : OnLattice t x) :
    t = 3 * (overOf x - upOf t x) - 4 * upOf t x ∧ x = 2 * (overOf x - upOf t x) + 2 * upOf t x := by
  obtain ⟨m, hm⟩ := h; unfold upOf overOf; omega

theorem lattice_unique {t x a b : Int} (h1 : t = 3 * a + 4 * b) (h2 : x = 2 * a - 2 * b) :
    upOf t x = -b ∧ overOf x = a - b := by
  unfold upOf overOf; subst h1 h2; omega

theorem upOf_add {t x s y : Int} (h : OnLattice t x) (h' : OnLattice s y) :
    upOf (t + s) (x + y) = upOf t x + upOf s y := by
  obtain ⟨m, hm⟩ := h; obtain ⟨n, hn⟩ := h'; unfold upOf; omega

theorem overOf_add {t x s y : Int} (h : OnLattice t x) (h' : OnLattice s y) :
    overOf (x + y) = overOf x + overOf y := by
  obtain ⟨m, hm⟩ := h; obtain ⟨n, hn⟩ := h'; unfold overOf; omega

theorem lattice_onto (u o : Int) : ∃ t x, OnLattice t x ∧ upOf t x = u ∧ overOf x = o := by
  refine ⟨3 * o - 7 * u, 2 * o, ⟨o - 2 * u, by omega⟩, ?_, ?_⟩ <;> simp only [upOf, overOf] <;> omega

def TriTop (x : Row) (t : Nat) (c : Int) : Prop :=
  evolve t x c = false ∧ evolve t x (c + 1) = false ∧ evolve t x (c + 2) = false ∧
  evolve t x (c - 1) = true ∧ evolve t x (c + 3) = true ∧
  evolve (t + 1) x c = false ∧ evolve (t + 1) x (c + 1) = false ∧ evolve (t + 2) x c = false ∧
  evolve (t - 1) x (c + 1) = true

instance (x : Row) (t : Nat) (c : Int) : Decidable (TriTop x t c) := by unfold TriTop; infer_instance

theorem evolve_eq_bit (x : Row) (a : Int) (n t : Nat) (c : Int) (h1 : a + t ≤ c) (h2 : c + t < a + n) :
    evolve t x c = (bitRun n t (bitsOf x a n)).testBit (c - a).toNat := by
  have := bitRun_sound (Nat.le_refl n) (holds_bitsOf x a n) t (c - a).toNat (by omega) (by omega)
  rwa [show a + (((c - a).toNat : Nat) : Int) = c by omega] at this

def triTopB (B : Nat → Nat) (a : Int) (t : Nat) (c : Int) : Bool :=
  let g := fun (s : Nat) (y : Int) => (B s).testBit (y - a).toNat
  !g t c && !g t (c + 1) && !g t (c + 2) && g t (c - 1) && g t (c + 3) &&
  !g (t + 1) c && !g (t + 1) (c + 1) && !g (t + 2) c && g (t - 1) (c + 1)

theorem triTop_iff_bits (x : Row) (a : Int) (n t : Nat) (c : Int) (h1 : a + t + 2 ≤ c - 1)
    (h2 : c + 3 + t + 2 < a + n) :
    TriTop x t c ↔ triTopB (fun s => bitRun n s (bitsOf x a n)) a t c = true := by
  unfold TriTop triTopB
  rw [evolve_eq_bit x a n t c (by omega) (by omega), evolve_eq_bit x a n t (c + 1) (by omega) (by omega),
    evolve_eq_bit x a n t (c + 2) (by omega) (by omega), evolve_eq_bit x a n t (c - 1) (by omega) (by omega),
    evolve_eq_bit x a n t (c + 3) (by omega) (by omega), evolve_eq_bit x a n (t + 1) c (by omega) (by omega),
    evolve_eq_bit x a n (t + 1) (c + 1) (by omega) (by omega), evolve_eq_bit x a n (t + 2) c (by omega) (by omega),
    evolve_eq_bit x a n (t - 1) (c + 1) (by omega) (by omega)]
  simp [and_assoc]

end Rule110
