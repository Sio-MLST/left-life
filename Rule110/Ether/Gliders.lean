import Rule110.Ether.Ether
import Rule110.Fast.PeriodicEnds

namespace Rule110

def etherNat : Nat := bitsOf etherRow 0 14

theorem cyc_ether (o i : Int) : cyc 14 etherNat o i = etherRow (i - o) := by
  show (bitsOf etherRow 0 14).testBit (((i - o) % ((14 : Nat) : Int)).toNat) = _
  rw [bitsOf_testBit, decide_eq_true (show ((i - o) % ((14 : Nat) : Int)).toNat < 14 by omega), Bool.true_and]
  rw [show (0 : Int) + ((((i - o) % ((14 : Nat) : Int)).toNat : Nat) : Int) = (i - o) + 14 * (-((i - o) / 14))
    by omega]
  exact etherRow_period _ _ ⟨_, rfl⟩

def etherBack (o : Int) : Back := ⟨14, etherNat, o⟩

theorem etherBack_row (o i : Int) : (etherBack o).row i = etherRow (i - o) := cyc_ether o i

def glider (core k : Nat) (pl pr : Int) : Config := ⟨etherBack (-pl), etherBack (-pr), 0, k, core⟩

theorem glider_good (core k : Nat) (pl pr : Int) : (glider core k pl pr).Good :=
  ⟨show 0 < 14 by decide, show 0 < 14 by decide⟩

theorem glider_left (core k : Nat) (pl pr : Int) {i : Int} (h : i < 0) :
    (glider core k pl pr).row i = etherRow (i + pl) := by
  rw [Config.row_left _ h]
  show (etherBack (-pl)).row i = _
  rw [etherBack_row, Int.sub_neg]

theorem glider_right (core k : Nat) (pl pr : Int) {i : Int} (h : (k : Int) ≤ i) :
    (glider core k pl pr).row i = etherRow (i + pr) := by
  rw [Config.row_right _ (show (0 : Int) + (k : Int) ≤ i by omega)]
  show (etherBack (-pr)).row i = _
  rw [etherBack_row, Int.sub_neg]

end Rule110
