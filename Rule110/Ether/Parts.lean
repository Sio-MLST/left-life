import Rule110.Ether.PhaseTables

namespace Rule110

structure Part where
  kind : GliderKind
  t : Nat
  ht : t < kind.returns.T
  off : Int

def Part.entry (q : Part) : Int × Nat × Nat := q.kind.gdef.tab[q.t]'(by rw [GliderKind.gdef_tab_length]; exact q.ht)

def Part.right (q : Part) : Int := q.kind.gdef.pr + 4 * (q.t : Int) - q.off

def Part.left (q : Part) : Int := q.kind.gdef.pl + 4 * (q.t : Int) - q.off

def partPieces (ps : List Part) : List (Int × Nat × Nat × Int) :=
  ps.map fun q => (q.entry.1 + q.off, q.entry.2.1, q.entry.2.2, q.right)

def Part.before (q r : Part) : Bool := decide (q.entry.1 + q.off + q.entry.2.2 ≤ r.entry.1 + r.off)

def partsJoin : List Part → Bool
  | q :: r :: rest =>
      ((q.right - r.left) % 14 == 0) && q.before r && partsJoin (r :: rest)
  | _ => true

theorem GliderKind.config_row (g : GliderKind) :
    g.config.row = gliderRow g.word.core g.word.k g.word.pl g.word.pr := by
  funext i
  by_cases h1 : i < 0
  · rw [Config.row_left _ h1]; simp only [gliderRow, h1, ite_true]
    show (etherBack (-g.word.pl)).row i = _; rw [etherBack_row, Int.sub_neg]
  · by_cases h2 : i < g.word.k
    · show Config.row ⟨_, _, 0, _, _⟩ i = _
      simp [Config.row, gliderRow, h1, h2]
    · exact (glider_right _ _ _ _ (i := i) (by omega)).trans (by simp [gliderRow, h1, h2])

theorem Part.row (q : Part) :
    placeRow q.left [(q.entry.1 + q.off, q.entry.2.1, q.entry.2.2, q.right)] =
      shiftRow (evolve q.t (gliderRow q.kind.word.core q.kind.word.k q.kind.word.pl q.kind.word.pr)) q.off := by
  rw [GliderKind.phase _ _ (by have := q.ht; omega)]
  have he : q.kind.gdef.tab[q.t]! = q.entry := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [GliderKind.gdef_tab_length]; exact q.ht)]; rfl
  simp only [GDef.rowAt, he]
  funext i
  simp only [shiftRow, placeRow, etherAt, Part.left, Part.right]
  by_cases h1 : i < q.entry.1 + q.off
  · simp only [h1, show i - q.off < q.entry.1 by omega, ite_true]; congr 1; omega
  · by_cases h2 : i < q.entry.1 + q.off + q.entry.2.2
    · simp only [h1, h2, show ¬ i - q.off < q.entry.1 by omega, show i - q.off < q.entry.1 + q.entry.2.2 by omega,
        ite_true, ite_false]; congr 2; omega
    · simp only [h1, h2, show ¬ i - q.off < q.entry.1 by omega, show ¬ i - q.off < q.entry.1 + q.entry.2.2 by omega,
        ite_false]; congr 1; omega

end Rule110
