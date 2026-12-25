import Rule110.Fast.CollisionRun
import Rule110.Ether.Measure
import Rule110.Ether.En

namespace Rule110

def GliderKind.piece? (g : GliderKind) (t : Nat) (d : Int) : Option Piece :=
  g.gdef.tab[t]?.map fun e => (d + e.1, e.2.1, e.2.2, g.gdef.pr + 4 * (t : Int) - d)

def GliderKind.leftAt (g : GliderKind) (t : Nat) (d : Int) : Int := g.gdef.pl + 4 * (t : Int) - d

def sideRows : GliderKind → Option (Int × Int)
  | .A => do pure ((← rowLeft? .A), (← rowRight? .A))
  | .A2 => do pure ((← rowLeft? .A2), (← rowRight? .A2))
  | .A3 => do pure ((← rowLeft? .A3), (← rowRight? .A3))
  | .A4 => do pure ((← rowLeft? .A4), (← rowRight? .A4))
  | .Ebar => some (ebarRowLeft, ebarRowRight)
  | .E => eSides.map Prod.fst
  | .E2 => e2Sides.map Prod.fst
  | .E4 => e4Sides.map Prod.fst
  | .E5 => e5Sides.map Prod.fst
  | _ => none

def sideCols : GliderKind → Option (Int × Int)
  | .C2 => some (c2ColLeft, c2ColRight)
  | .Ebar => some (ebarColLeft, ebarColRight)
  | .E => eSides.map Prod.snd
  | .E2 => e2Sides.map Prod.snd
  | .E4 => e4Sides.map Prod.snd
  | .E5 => e5Sides.map Prod.snd
  | _ => none

namespace PlacedGlider

def upKey (p : PlacedGlider) (τ : Int) (right : Bool) : Option Int :=
  (sideRows p.kind).map fun o => 3 * p.d - 2 * (τ - p.t) + if right then o.2 else o.1

def col (p : PlacedGlider) (right : Bool) : Option Int :=
  (sideCols p.kind).map fun o => p.d + if right then o.2 else o.1

end PlacedGlider

def upBetween (τ : Int) (p q : PlacedGlider) : Option Int := do
  let a ← p.upKey τ true
  let b ← q.upKey τ false
  if (b - a) % 14 = 0 then pure ((b - a) / 14) else none

def overBetween (p q : PlacedGlider) : Option Int := do
  let a ← p.col true
  let b ← q.col false
  if (b - a) % 2 = 0 then pure (overOf (b - a)) else none

end Rule110
