import Rule110.Ether.Parts
import Rule110.Ether.Measure
import Rule110.Ether.Residue

namespace Rule110

structure PlacedEbar where
  t : Nat
  ht : t < GliderKind.Ebar.returns.T
  off : Int

def PlacedEbar.part (a : PlacedEbar) : Part := ⟨.Ebar, a.t, a.ht, a.off⟩

theorem ebar_T_pos : (0 : Int) < GliderKind.Ebar.returns.T := by
  have := GliderKind.Ebar.returns.pos; omega

def PlacedEbar.ofTime (t : Int) (x : Int) : PlacedEbar :=
  ⟨(t % (GliderKind.Ebar.returns.T : Int)).toNat,
   (Int.toNat_lt (Int.emod_nonneg t (Int.ne_of_gt ebar_T_pos))).mpr (Int.emod_lt_of_pos t ebar_T_pos),
   x + GliderKind.Ebar.returns.d * (t / (GliderKind.Ebar.returns.T : Int))⟩

def ebarNext (a : PlacedEbar) (u o : Int) : PlacedEbar :=
  let x := a.off + (ebarColRight - ebarColLeft) + 2 * o
  let t := (2 * (a.t : Int) + 14 * u + (ebarRowRight - ebarRowLeft) - 3 * (x - a.off)) / 2
  PlacedEbar.ofTime t x

def ebarSpacing (a b : PlacedEbar) : Int × Int :=
  (((ebarRowLeft + 3 * b.off + 2 * (b.t : Int)) - (ebarRowRight + 3 * a.off + 2 * (a.t : Int))) / 14,
   (b.off + ebarColLeft - (a.off + ebarColRight)) / 2)

structure EbarGap where
  up : UpDist
  over : OverDist
  n : Nat

structure EbarChain where
  first : PlacedEbar
  spacings : List (Int × Int)

def EbarChain.placedAux : PlacedEbar → List (Int × Int) → List PlacedEbar
  | a, [] => [a]
  | a, (u, o) :: rest => a :: placedAux (ebarNext a u o) rest

def EbarChain.placed (c : EbarChain) : List PlacedEbar := EbarChain.placedAux c.first c.spacings

def EbarChain.parts (c : EbarChain) : List Part := c.placed.map PlacedEbar.part

def EbarChain.row (c : EbarChain) (pl : Int) : Row := placeRow pl (partPieces c.parts)

def ebarApart (a b : PlacedEbar) : Bool := a.part.before b.part

def EbarChain.admissible (c : EbarChain) (cu : UpDist) (co : OverDist) : Bool :=
  c.spacings.all (fun s => decide (s.1 % (upMod : Int) = cu.val ∧ s.2 % (overMod : Int) = co.val))
  && (c.placed.zip c.placed.tail).all fun p => ebarApart p.1 p.2

end Rule110
