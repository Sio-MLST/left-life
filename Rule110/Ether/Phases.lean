import Rule110.Ether.Periodic

namespace Rule110

def phaseCheck (core k : Nat) (pl pr : Int) (T : Nat) (s : Int) (c n : Nat) (L R : Int) (m : Nat) : Bool :=
  bitsAgree (bitRun ((R - L).toNat + 2 * m) T (bitsOf (gliderRow core k pl pr) (L - m) ((R - L).toNat + 2 * m)))
    (bitsOf (placeRow (pl + 4 * T) [(s, c, n, pr + 4 * T)]) (L - m) ((R - L).toNat + 2 * m))
    (0 + T) ((R - L).toNat + 2 * m - T)

theorem evolve_gliderRow_placed (core k : Nat) (pl pr : Int) (T : Nat) (s : Int) (c n : Nat) (L R : Int) (m : Nat)
    (hL : L ≤ 0) (hLs : L ≤ s) (hR : (k : Int) ≤ R) (hRs : s + n ≤ R) (hm : 2 * T ≤ m)
    (h : phaseCheck core k pl pr T s c n L R m = true) :
    evolve T (gliderRow core k pl pr) = placeRow (pl + 4 * T) [(s, c, n, pr + 4 * T)] := by
  apply evolve_eq_of_check _ _ L R pl pr T m
  · intro i hi; simp [gliderRow, show i < 0 by omega]
  · intro i hi; simp [gliderRow, show ¬ i < 0 by omega, show ¬ i < (k : Int) by omega]
  · intro i hi; simp only [placeRow, etherAt, show i < s by omega, ite_true]
    congr 1; omega
  · intro i hi; simp only [placeRow, etherAt, show ¬ i < s by omega, show ¬ i < s + n by omega, ite_false]
    congr 1; omega
  · exact hm
  · omega
  · exact h

end Rule110
