import Rule110.Ether.Measure

namespace Rule110

def eKinds : List GliderKind := [.E, .E2, .E4, .E5]

def eSize : GliderKind → Int
  | .E => 1
  | .E2 => 2
  | .E4 => 4
  | .E5 => 5
  | _ => 0

memo e2Trace : List Nat := bitTrace 300 (GliderKind.E2.returns.T + 3) (bitsOf GliderKind.E2.config.row (-120) 300)

memo e4Trace : List Nat := bitTrace 300 (GliderKind.E4.returns.T + 3) (bitsOf GliderKind.E4.config.row (-120) 300)

memo e5Trace : List Nat := bitTrace 300 (GliderKind.E5.returns.T + 3) (bitsOf GliderKind.E5.config.row (-120) 300)

def eRowsOf : GliderKind → Nat → Nat
  | .E => eRows
  | .E2 => cachedRun e2Trace 300 (bitsOf GliderKind.E2.config.row (-120) 300)
  | .E4 => cachedRun e4Trace 300 (bitsOf GliderKind.E4.config.row (-120) 300)
  | .E5 => cachedRun e5Trace 300 (bitsOf GliderKind.E5.config.row (-120) 300)
  | g => kindRows g

def SizeTop (x : Row) (n t : Nat) (c : Int) : Prop :=
  evolve t x (c - 1) = true ∧ (∀ j : Nat, j < n → evolve t x (c + j) = false) ∧ evolve t x (c + n) = true

def sizeTopB (B : Nat → Nat) (a : Int) (n t : Nat) (c : Int) : Bool :=
  (B t).testBit (c - 1 - a).toNat && (List.range n).all (fun j => !(B t).testBit (c + (j : Int) - a).toNat) &&
  (B t).testBit (c + (n : Int) - a).toNat

def bigTops (g : GliderKind) : List (Nat × Int) :=
  (List.range g.returns.T).flatMap fun (t : Nat) => (List.range 150).filterMap fun (k : Nat) =>
    let c := -40 + (k : Int)
    if sizeTopB (eRowsOf g) (-120) 8 (t + 1) c then some (t + 1, c) else none

memo bigE : List (Nat × Int) := bigTops .E

memo bigE2 : List (Nat × Int) := bigTops .E2

memo bigE4 : List (Nat × Int) := bigTops .E4

memo bigE5 : List (Nat × Int) := bigTops .E5

def bigLit : GliderKind → List (Nat × Int)
  | .E => bigE
  | .E2 => bigE2
  | .E4 => bigE4
  | .E5 => bigE5
  | _ => []

theorem bigTops_lit (g : GliderKind) (hg : g ∈ eKinds) : bigTops g = bigLit g := by
  simp only [eKinds, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact bigE_eq.symm
  · exact bigE2_eq.symm
  · exact bigE4_eq.symm
  · exact bigE5_eq.symm

theorem bigLit_one : eKinds.all (fun g => (bigLit g).length == 1) = true := by decide +kernel

theorem bigTops_one : eKinds.all (fun g => (bigTops g).length == 1) = true := by
  refine List.all_eq_true.mpr fun g hg => ?_
  rw [bigTops_lit g hg]
  exact List.all_eq_true.mp bigLit_one g hg

def bigTop? (g : GliderKind) : Option (Nat × Int) := (bigTops g).head?

def eSidesFrom (g : GliderKind) (top : Option (Nat × Int)) : Option ((Int × Int) × (Int × Int)) :=
  top.map fun q =>
    let t : Int := q.1
    let n := eSize g
    ((3 * q.2 - 2 * (t - 7), 3 * (q.2 + 2 * n + 5) - 2 * (t + 5 * n - 2)), (q.2, q.2 + 2 * n + 5))

def eSidesOf (g : GliderKind) : Option ((Int × Int) × (Int × Int)) := eSidesFrom g (bigTop? g)

def eSides : Option ((Int × Int) × (Int × Int)) := eSidesFrom .E bigE.head?

def e2Sides : Option ((Int × Int) × (Int × Int)) := eSidesFrom .E2 bigE2.head?

def e4Sides : Option ((Int × Int) × (Int × Int)) := eSidesFrom .E4 bigE4.head?

def e5Sides : Option ((Int × Int) × (Int × Int)) := eSidesFrom .E5 bigE5.head?

theorem eSides_eq : eSides = eSidesOf .E := by unfold eSides eSidesOf bigTop?; rw [bigE_eq]

theorem e2Sides_eq : e2Sides = eSidesOf .E2 := by unfold e2Sides eSidesOf bigTop?; rw [bigE2_eq]

theorem e4Sides_eq : e4Sides = eSidesOf .E4 := by unfold e4Sides eSidesOf bigTop?; rw [bigE4_eq]

theorem e5Sides_eq : e5Sides = eSidesOf .E5 := by unfold e5Sides eSidesOf bigTop?; rw [bigE5_eq]

theorem eRowsOf_eq (g : GliderKind) (hg : g ∈ eKinds) : eRowsOf g = rowBits g.config.row (-120) 300 := by
  simp only [eKinds, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact eRows_eq
  · exact cachedRun_eq e2Trace_eq
  · exact cachedRun_eq e4Trace_eq
  · exact cachedRun_eq e5Trace_eq

def sizeCheck (g : GliderKind) (n t : Nat) (c : Int) : Bool :=
  decide (-120 + (t : Int) ≤ c - 1) && decide (c + n + t < 180) && sizeTopB (eRowsOf g) (-120) n t c

theorem sizeCheck_sound (g : GliderKind) (hg : g ∈ eKinds) (n t : Nat) (c : Int) (h : sizeCheck g n t c = true) :
    SizeTop g.config.row n t c := by
  simp only [sizeCheck, sizeTopB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  rw [eRowsOf_eq g hg] at h3 h4 h5
  have e : ∀ y : Int, c - 1 ≤ y → y ≤ c + n → evolve t g.config.row y = (rowBits g.config.row (-120) 300 t).testBit
      (y - -120).toNat := fun y hy hy' => evolve_eq_bit _ _ 300 t y (by omega) (by omega)
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · rw [e _ (by omega) (by omega)]; exact h3
  · rw [e _ (by omega) (by omega)]; exact h4 j hj
  · rw [e _ (by omega) (by omega)]; exact h5

def triCheck (g : GliderKind) (ph t c : Int) : Bool :=
  decide (0 ≤ t) && decide (-120 + t + 2 ≤ c - 1) && decide (c + 3 + t + 2 < 180) &&
    triTopB (eRowsOf g) (-120) t.toNat c && decide ((c + ph + 4 * t) % 14 = 0)

theorem triCheck_sound (g : GliderKind) (hg : g ∈ eKinds) (ph t c : Int) (h : triCheck g ph t c = true) :
    ∃ s : Nat, (s : Int) = t ∧ TriTop g.config.row s c ∧ (c + ph + 4 * (s : Int)) % 14 = 0 := by
  simp only [triCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have ht := Int.toNat_of_nonneg h0
  rw [eRowsOf_eq g hg] at h3
  exact ⟨_, ht, (triTop_iff_bits _ (-120) 300 _ _ (by rw [ht]; exact h1) (by rw [ht]; exact h2)).2 h3,
    by rw [ht]; exact h4⟩

def chainCheck (g : GliderKind) (q : Nat × Int) : Bool :=
  sizeCheck g 8 q.1 q.2 &&
    (List.range (eSize g).toNat).all fun j => sizeCheck g 5 (q.1 + 7 + 5 * j) (q.2 + 3 + 2 * (j : Int))

def sidesCheck (g : GliderKind) (q : Nat × Int) : Bool :=
  triCheck g g.word.pl ((q.1 : Int) - 7 + g.returns.T) (q.2 + g.returns.d) &&
    triCheck g g.word.pr ((q.1 : Int) + 5 * eSize g - 2) (q.2 + 2 * eSize g + 5)

theorem eChecks : eKinds.all (fun g => (bigLit g).head?.all fun q => chainCheck g q && sidesCheck g q) = true := by
  decide +kernel

theorem eCheck_of_top (g : GliderKind) (hg : g ∈ eKinds) (q : Nat × Int) (hq : bigTop? g = some q) :
    chainCheck g q = true ∧ sidesCheck g q = true := by
  have h := List.all_eq_true.mp eChecks g hg
  rw [← bigTops_lit g hg, show (bigTops g).head? = some q from hq] at h
  exact Bool.and_eq_true_iff.mp h

theorem eChain (g : GliderKind) (hg : g ∈ eKinds) (q : Nat × Int) (hq : bigTop? g = some q) :
    SizeTop g.config.row 8 q.1 q.2 ∧
    ∀ j : Nat, (j : Int) < eSize g → SizeTop g.config.row 5 (q.1 + 7 + 5 * j) (q.2 + 3 + 2 * (j : Int)) := by
  have h := (eCheck_of_top g hg q hq).1
  simp only [chainCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  refine ⟨sizeCheck_sound g hg _ _ _ h.1, fun j hj => sizeCheck_sound g hg _ _ _ (h.2 j (by omega))⟩

theorem eSides_tri (g : GliderKind) (hg : g ∈ eKinds) (q : Nat × Int) (hq : bigTop? g = some q) :
    (∃ t : Nat, (t : Int) = (q.1 : Int) - 7 + g.returns.T ∧ TriTop g.config.row t (q.2 + g.returns.d) ∧
      (q.2 + g.returns.d + g.word.pl + 4 * (t : Int)) % 14 = 0) ∧
    (∃ t : Nat, (t : Int) = (q.1 : Int) + 5 * eSize g - 2 ∧ TriTop g.config.row t (q.2 + 2 * eSize g + 5) ∧
      (q.2 + 2 * eSize g + 5 + g.word.pr + 4 * (t : Int)) % 14 = 0) := by
  have h := (eCheck_of_top g hg q hq).2
  simp only [sidesCheck, Bool.and_eq_true] at h
  exact ⟨triCheck_sound g hg _ _ _ h.1, triCheck_sound g hg _ _ _ h.2⟩

end Rule110
