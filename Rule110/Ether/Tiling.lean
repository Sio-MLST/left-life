import Rule110.Ether.PhaseTables
import Rule110.Rule.LightCone

namespace Rule110

structure PlacedGlider where
  kind : GliderKind
  t : Nat
  ht : t < kind.returns.T
  d : Int

namespace PlacedGlider

def row (p : PlacedGlider) : Row := shiftRow (p.kind.gdef.rowAt p.t) p.d

def entry (p : PlacedGlider) : Int × Nat × Nat := p.kind.gdef.tab[p.t]'(by rw [GliderKind.gdef_tab_length]; exact p.ht)

def lo (p : PlacedGlider) : Int := p.d + p.entry.1

def hi (p : PlacedGlider) : Int := p.lo + p.entry.2.2

def Certified (p : PlacedGlider) : Prop := p.t < p.kind.returns.T ∧ p.t < p.kind.gdef.tab.length

def leftPhase (p : PlacedGlider) : Int := p.kind.gdef.pl + 4 * p.t - p.d

def rightPhase (p : PlacedGlider) : Int := p.kind.gdef.pr + 4 * p.t - p.d

def advance (p : PlacedGlider) : PlacedGlider :=
  if h : p.t + 1 < p.kind.returns.T then ⟨p.kind, p.t + 1, h, p.d⟩
  else ⟨p.kind, 0, p.kind.returns.pos, p.d + p.kind.returns.d⟩

def width (p : PlacedGlider) : Int := p.leftPhase - p.rightPhase

end PlacedGlider

namespace Crossing

def piece (g : PlacedGlider) : Int × Nat × Nat × Int := (g.lo, g.entry.2.1, g.entry.2.2, g.rightPhase)

def row (P : Int) (gs : List PlacedGlider) : Row := placeRow P (gs.map piece)

end Crossing

def TilesAux (x : Row) : Bool → Int → Int → List PlacedGlider → Prop
  | _, s, b, [] => ∃ ph, AgreeOn x (fun i => etherRow (i + ph)) s b
  | first, s, b, [p] => p.Certified ∧ (if first then s < p.hi else s ≤ p.lo) ∧ p.lo < b ∧ AgreeOn x p.row s b
  | first, s, b, p :: q :: rest => ∃ s', p.Certified ∧ (if first then s < p.hi else s ≤ p.lo) ∧ p.hi ≤ s' ∧
      AgreeOn x p.row s s' ∧ (p.rightPhase - q.leftPhase) % 14 = 0 ∧ TilesAux x false s' b (q :: rest)

def TilesInside (a b : Int) (gs : List PlacedGlider) : Prop := ∀ p ∈ gs, a ≤ p.lo ∧ p.hi ≤ b

def Tiles (x : Row) (s b : Int) (gs : List PlacedGlider) : Prop := TilesAux x true s b gs

theorem width_sum (x : Row) (first : Bool) (s b : Int) (p : PlacedGlider) (rest : List PlacedGlider)
    (h : TilesAux x first s b (p :: rest)) :
    ((p :: rest).map PlacedGlider.width).sum % 14 = (p.leftPhase - ((p :: rest).getLast (by simp)).rightPhase) % 14 := by
  induction rest generalizing first s p with
  | nil => simp [PlacedGlider.width]
  | cons q rest ih =>
    obtain ⟨s', -, -, -, -, hpq, hrest⟩ := h
    have := ih false s' q hrest
    simp only [List.map_cons, List.sum_cons, List.getLast_cons_cons] at this ⊢
    unfold PlacedGlider.width at this ⊢
    omega

end Rule110
