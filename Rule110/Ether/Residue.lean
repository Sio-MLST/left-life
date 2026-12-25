import Rule110.Ether.Kinds
import Rule110.Ether.Lattice

namespace Rule110

def ebarTime : Nat := GliderKind.Ebar.returns.T

def ebarShift : Int := -GliderKind.Ebar.returns.d

theorem ebar_returns : ∀ i, evolve ebarTime GliderKind.Ebar.config.row i = GliderKind.Ebar.config.row (i + ebarShift) :=
  fun i => by rw [show i + ebarShift = i - GliderKind.Ebar.returns.d by unfold ebarShift; omega]; exact GliderKind.Ebar.returns.sound i

theorem ebar_onLattice : OnLattice ebarTime (-ebarShift) := by
  unfold OnLattice ebarTime ebarShift; decide +kernel

def upMod : Nat := (-(upOf ebarTime (-ebarShift))).toNat

def overMod : Nat := (-(overOf (-ebarShift))).toNat

instance : NeZero upMod := ⟨by unfold upMod upOf ebarTime ebarShift; decide +kernel⟩

instance : NeZero overMod := ⟨by unfold overMod overOf ebarShift; decide +kernel⟩

abbrev UpDist := Fin upMod

abbrev OverDist := Fin overMod

def Residue.ofInt (m : Nat) [NeZero m] (n : Int) : Fin m := Fin.ofNat m (n % (m : Int)).toNat

def Residue.ofNat (m : Nat) [NeZero m] (n : Nat) : Fin m := Fin.ofNat m n

theorem Residue.dvd_iff_dvd_ofNat (m d c : Nat) [NeZero m] (h : d ∣ m) : d ∣ c ↔ d ∣ (Residue.ofNat m c).val :=
  (Nat.dvd_mod_iff h).symm

end Rule110
