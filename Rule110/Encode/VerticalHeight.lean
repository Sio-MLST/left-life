import Rule110.Encode.BlockChain

namespace Rule110

def symPair : Sym → List Block
  | .Y => [.I, .I]
  | .N => [.I, .J]

def appendantCost (x : List Sym) : Nat :=
  76 * (x.filter (· == Sym.Y)).length + 80 * (x.filter (· == Sym.N)).length + (if x.isEmpty then 43 else 60)

theorem leftV_cons (x : List Sym) (xs : List (List Sym)) : leftV (x :: xs) = appendantCost x + leftV xs := by
  unfold leftV appendantCost
  simp only [List.flatMap_cons, List.filter_append, List.length_append, id, List.filter_cons]
  cases x.isEmpty <;> simp <;> omega

namespace BlockDesign

variable (D : BlockDesign)

def seamRowsScaled (b : Block) : Option Int :=
  (D.gliders b).head?.bind fun a => (D.gliders b).getLast?.map fun q =>
    (-GliderKind.Ebar.returns.d) * ((a.t : Int) - q.t) + (GliderKind.Ebar.returns.T : Int) * (q.off - a.off)

def aHeightScaled (_D : BlockDesign) : Option Int :=
  some (8 * (blockRight .A 0 - blockLeft .A 0) * (GliderKind.A.returns.T : Int) / GliderKind.A.returns.d)

def LeftVRequirement (cY cN cNonempty cEmpty : Nat) : Prop :=
  ∃ a sH sI sJ sK sL : Int, D.aHeightScaled = some a ∧ D.seamRowsScaled .H = some sH ∧
    D.seamRowsScaled .I = some sI ∧ D.seamRowsScaled .J = some sJ ∧ D.seamRowsScaled .K = some sK ∧
    D.seamRowsScaled .L = some sL ∧ 0 < a ∧
    2 * (sI + sI) ≤ a * cY ∧ 2 * (sI + sJ) ≤ a * cN ∧ 2 * (sK + sH - sI) ≤ a * cNonempty ∧ 2 * sL ≤ a * cEmpty

theorem symPair_heights (a : Int) (s : Block → Int) (hY : 2 * (s .I + s .I) ≤ a * 76)
    (hN : 2 * (s .I + s .J) ≤ a * 80) : ∀ x : List Sym,
    2 * ((x.flatMap symPair).map s).sum
      ≤ a * (76 * ((x.filter (· == Sym.Y)).length : Int) + 80 * ((x.filter (· == Sym.N)).length : Int))
  | [] => by simp
  | .Y :: t => by
    have ih := symPair_heights a s hY hN t
    have h1 : ((Sym.Y :: t).filter (· == Sym.Y)).length = (t.filter (· == Sym.Y)).length + 1 := rfl
    have h2 : ((Sym.Y :: t).filter (· == Sym.N)).length = (t.filter (· == Sym.N)).length := rfl
    simp only [List.flatMap_cons, symPair, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, h1, h2]
    push_cast
    simp only [Int.mul_add, Int.mul_one] at ih hY hN ⊢
    omega
  | .N :: t => by
    have ih := symPair_heights a s hY hN t
    have h1 : ((Sym.N :: t).filter (· == Sym.Y)).length = (t.filter (· == Sym.Y)).length := rfl
    have h2 : ((Sym.N :: t).filter (· == Sym.N)).length = (t.filter (· == Sym.N)).length + 1 := rfl
    simp only [List.flatMap_cons, symPair, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, h1, h2]
    push_cast
    simp only [Int.mul_add, Int.mul_one] at ih hY hN ⊢
    omega

theorem appendant_heights (a : Int) (s : Block → Int) (hY : 2 * (s .I + s .I) ≤ a * 76)
    (hN : 2 * (s .I + s .J) ≤ a * 80) (hK : 2 * (s .K + s .H - s .I) ≤ a * 60) (hL : 2 * s .L ≤ a * 43) :
    ∀ x : List Sym, 2 * ((appendantBlocks x).map s).sum ≤ a * (appendantCost x : Int)
  | [] => by
    show 2 * (s .L + 0) ≤ a * 43
    omega
  | .Y :: t => by
    have h := symPair_heights a s hY hN t
    have e : appendantBlocks (.Y :: t) = .K :: .H :: .I :: t.flatMap symPair := rfl
    have c : appendantCost (.Y :: t) = 76 * ((t.filter (· == Sym.Y)).length + 1)
        + 80 * (t.filter (· == Sym.N)).length + 60 := rfl
    rw [e, c]
    simp only [List.map_cons, List.sum_cons]
    push_cast
    simp only [Int.mul_add, Int.mul_one] at h hY hK ⊢
    omega
  | .N :: t => by
    have h := symPair_heights a s hY hN t
    have e : appendantBlocks (.N :: t) = .K :: .H :: .J :: t.flatMap symPair := rfl
    have c : appendantCost (.N :: t) = 76 * (t.filter (· == Sym.Y)).length
        + 80 * ((t.filter (· == Sym.N)).length + 1) + 60 := rfl
    rw [e, c]
    simp only [List.map_cons, List.sum_cons]
    push_cast
    simp only [Int.mul_add, Int.mul_one] at h hN hK ⊢
    omega

theorem twice_list_height (h : D.LeftVRequirement 76 80 60 43) (apps : List (List Sym)) (right : List Block)
    (hr : rightBlocks apps = some right) :
    ∃ (a : Int) (s : Block → Int), D.aHeightScaled = some a ∧ (∀ b ∈ right, D.seamRowsScaled b = some (s b)) ∧
      2 * (right.map s).sum ≤ a * (leftV apps : Int) := by
  obtain ⟨a, sH, sI, sJ, sK, sL, ha, hH, hI, hJ, hK, hL, -, hY, hN, hNE, hE⟩ := h
  let s : Block → Int := fun
    | .H => sH | .I => sI | .J => sJ | .K => sK | .L => sL | _ => 0
  have all : ∀ xs : List (List Sym), 2 * ((xs.flatMap appendantBlocks).map s).sum ≤ a * (leftV xs : Int) := by
    intro xs
    induction xs with
    | nil => show 2 * (0 : Int) ≤ a * 0; omega
    | cons x xs ih =>
      have hx := appendant_heights a s hY hN hNE hE x
      rw [leftV_cons]
      simp only [List.flatMap_cons, List.map_append, List.sum_append]
      push_cast
      simp only [Int.mul_add] at ih hx ⊢
      omega
  have mem : ∀ b ∈ apps.flatMap appendantBlocks, D.seamRowsScaled b = some (s b) := by
    intro b hb
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hb
    have hb' : b = .H ∨ b = .I ∨ b = .J ∨ b = .K ∨ b = .L := by
      match x, hx with
      | [], hx => simp [appendantBlocks] at hx; simp [hx]
      | c :: t, hx =>
        have e : ∃ z, (z = Block.I ∨ z = .J) ∧ appendantBlocks (c :: t) = .K :: .H :: z :: t.flatMap symPair := by
          cases c
          · exact ⟨.I, Or.inl rfl, rfl⟩
          · exact ⟨.J, Or.inr rfl, rfl⟩
        obtain ⟨z, hz, e⟩ := e
        rw [e] at hx
        simp only [List.mem_cons, List.mem_flatMap] at hx
        rcases hx with rfl | rfl | rfl | ⟨d, -, hd⟩
        · simp
        · simp
        · rcases hz with rfl | rfl <;> simp
        · cases d <;> simp [symPair] at hd <;> rcases hd with rfl | rfl <;> simp
    rcases hb' with rfl | rfl | rfl | rfl | rfl
    · exact hH
    · exact hI
    · exact hJ
    · exact hK
    · exact hL
  unfold rightBlocks at hr
  split at hr
  · rename_i rest hrest
    simp only [Option.some.injEq] at hr
    subst hr
    refine ⟨a, s, ha, fun b hb => mem b ?_, ?_⟩
    · rw [hrest]
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact List.mem_cons_of_mem _ hb
      · exact List.mem_cons_self
    · have := all apps
      rw [hrest] at this
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_nil, List.sum_nil] at this ⊢
      omega
  · simp at hr

end BlockDesign

end Rule110
