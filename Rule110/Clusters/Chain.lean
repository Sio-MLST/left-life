import Rule110.Encode.BlockChain
import Rule110.Encode.Walk

namespace Rule110

theorem spatial_length (x : Row) (a : Int) (n : Nat) : (spatial x a n).length = n := by
  simp [spatial]

theorem spatial_add (x : Row) (a : Int) (n m : Nat) :
    spatial x a (n + m) = spatial x a n ++ spatial x (a + n) m := by
  unfold spatial
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  show x (a + ((n + k : Nat) : Int)) = x (a + (n : Int) + (k : Int))
  congr 1
  omega

theorem spatial_congr (x y : Row) (a : Int) (n : Nat) (h : ∀ i, a ≤ i → i < a + n → x i = y i) :
    spatial x a n = spatial y a n := by
  unfold spatial
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  show x (a + (k : Int)) = y (a + (k : Int))
  exact h _ (by omega) (by omega)

theorem spatial_shift (x : Row) (s a : Int) (n : Nat) :
    spatial (fun i => x (i - s)) a n = spatial x (a - s) n := by
  unfold spatial
  apply List.map_congr_left
  intro k _
  show x (a + (k : Int) - s) = x (a - s + (k : Int))
  congr 1
  omega

theorem placeRow_phase {pl pl' : Int} (h : (pl - pl') % 14 = 0) (ps : List (Int × Nat × Nat × Int)) :
    placeRow pl ps = placeRow pl' ps := by
  funext i
  have e : etherRow (i + pl) = etherRow (i + pl') := etherRow_congr (by omega)
  cases ps with
  | nil => exact e
  | cons q rest =>
    obtain ⟨s, c, k, p⟩ := q
    simp only [placeRow, e]

theorem gliderLine_cons (ph : Int) (g : Part) (gs : List Part) (i : Int) :
    gliderLine ph (g :: gs) i =
      if i < g.lo then etherRow (i + g.left)
      else if i < g.hi then g.entry.2.1.testBit (i - g.lo).toNat
      else placeRow g.right (partPieces gs) i := rfl

theorem gliderLine_before (ph : Int) (g : Part) (gs : List Part) (i : Int) (h : i < g.lo) :
    gliderLine ph (g :: gs) i = etherRow (i + g.left) := by
  rw [gliderLine_cons, ite_eq_left h]

theorem gliderLine_ph (ph ph' : Int) (gs : List Part) (h : gs ≠ []) : gliderLine ph gs = gliderLine ph' gs := by
  cases gs with
  | nil => exact absurd rfl h
  | cons g gs => rfl

theorem gliderLine_cut_left (ph : Int) (A : List Part) (m : Part) (B : List Part) (i : Int)
    (hB : ∀ b, B.head? = some b → i < b.lo) :
    gliderLine ph (A ++ m :: B) i = gliderLine ph (A ++ [m]) i := by
  have key : ∀ (A : List Part) (pl : Int),
      placeRow pl (partPieces (A ++ m :: B)) i = placeRow pl (partPieces (A ++ [m])) i := by
    intro A
    induction A with
    | nil =>
      intro pl
      show (if i < m.lo then etherRow (i + pl) else if i < m.hi then m.entry.2.1.testBit (i - m.lo).toNat
          else placeRow m.right (partPieces B) i) =
        (if i < m.lo then etherRow (i + pl) else if i < m.hi then m.entry.2.1.testBit (i - m.lo).toNat
          else placeRow m.right [] i)
      have e : placeRow m.right (partPieces B) i = placeRow m.right [] i := by
        cases B with
        | nil => rfl
        | cons b B =>
          show (if i < b.lo then etherRow (i + m.right) else _) = etherRow (i + m.right)
          rw [ite_eq_left (hB b rfl)]
      rw [e]
    | cons a A ih =>
      intro pl
      show (if i < a.lo then etherRow (i + pl) else if i < a.hi then a.entry.2.1.testBit (i - a.lo).toNat
          else placeRow a.right (partPieces (A ++ m :: B)) i) =
        (if i < a.lo then etherRow (i + pl) else if i < a.hi then a.entry.2.1.testBit (i - a.lo).toNat
          else placeRow a.right (partPieces (A ++ [m])) i)
      rw [ih]
  cases A with
  | nil => exact key [] m.left
  | cons a A => exact key (a :: A) a.left

theorem gliderLine_cut_right (ph : Int) (x : Part) (B : List Part) (i : Int) :
    ∀ A : List Part, (∀ g ∈ (A ++ [x]).zip (A ++ [x]).tail, (g.1.right - g.2.left) % 14 = 0) →
      (∀ a ∈ A, a.hi ≤ i) → gliderLine ph (A ++ x :: B) i = gliderLine ph (x :: B) i
  | [], _, _ => rfl
  | a :: A, hm, hhi => by
    have ha : a.hi ≤ i := hhi a List.mem_cons_self
    have hlo : a.lo ≤ a.hi := by unfold Part.hi; omega
    have next : ∀ (h : Part) (t u : List Part), A ++ x :: B = h :: t → A ++ [x] = h :: u →
        gliderLine ph (a :: A ++ x :: B) i = gliderLine ph (x :: B) i := by
      intro h t u e1 e2
      have hph : (a.right - h.left) % 14 = 0 := by
        refine hm (a, h) ?_
        rw [List.cons_append, List.tail_cons, e2, List.zip_cons_cons]
        exact List.mem_cons_self
      have hm' : ∀ g ∈ (A ++ [x]).zip (A ++ [x]).tail, (g.1.right - g.2.left) % 14 = 0 := by
        intro g hg
        refine hm g ?_
        rw [List.cons_append, List.tail_cons, e2, List.zip_cons_cons]
        rw [e2, List.tail_cons] at hg
        exact List.mem_cons_of_mem _ hg
      rw [← gliderLine_cut_right ph x B i A hm' (fun y hy => hhi y (List.mem_cons_of_mem _ hy)),
        List.cons_append, gliderLine_cons, ite_eq_right (by omega), ite_eq_right (by omega), e1]
      show placeRow a.right (partPieces (h :: t)) i = placeRow h.left (partPieces (h :: t)) i
      rw [placeRow_phase hph]
    cases A with
    | nil => exact next x B [] rfl rfl
    | cons a' A' => exact next a' (A' ++ x :: B) (A' ++ [x]) rfl rfl

theorem gliderLine_shift (ph : Int) (x : Int) (g : Part) (gs : List Part) (i : Int) :
    gliderLine ph ((g :: gs).map (Part.shift x)) i = gliderLine ph (g :: gs) (i - x) := by
  have key : ∀ (l : List Part) (pl : Int),
      placeRow (pl - x) (partPieces (l.map (Part.shift x))) i = placeRow pl (partPieces l) (i - x) := by
    intro l
    induction l with
    | nil =>
      intro pl
      show etherRow (i + (pl - x)) = etherRow (i - x + pl)
      congr 1
      omega
    | cons q l ih =>
      intro pl
      have er : (q.shift x).right = q.right - x := by
        show q.kind.gdef.pr + 4 * (q.t : Int) - (q.off + x) = q.kind.gdef.pr + 4 * (q.t : Int) - q.off - x
        omega
      show (if i < q.entry.1 + (q.off + x) then etherRow (i + (pl - x))
          else if i < q.entry.1 + (q.off + x) + q.entry.2.2 then q.entry.2.1.testBit (i - (q.entry.1 + (q.off + x))).toNat
          else placeRow (q.shift x).right (partPieces (l.map (Part.shift x))) i) =
        (if i - x < q.entry.1 + q.off then etherRow (i - x + pl)
          else if i - x < q.entry.1 + q.off + q.entry.2.2 then q.entry.2.1.testBit (i - x - (q.entry.1 + q.off)).toNat
          else placeRow q.right (partPieces l) (i - x))
      rw [er, ih]
      by_cases h1 : i - x < q.entry.1 + q.off
      · rw [ite_eq_left h1, ite_eq_left (show i < q.entry.1 + (q.off + x) by omega)]
        congr 1
        omega
      · rw [ite_eq_right h1, ite_eq_right (show ¬ i < q.entry.1 + (q.off + x) by omega)]
        by_cases h2 : i - x < q.entry.1 + q.off + q.entry.2.2
        · rw [ite_eq_left h2, ite_eq_left (show i < q.entry.1 + (q.off + x) + q.entry.2.2 by omega)]
          congr 1
          omega
        · rw [ite_eq_right h2, ite_eq_right (show ¬ i < q.entry.1 + (q.off + x) + q.entry.2.2 by omega)]
  have el : (g.shift x).left = g.left - x := by
    show g.kind.gdef.pl + 4 * (g.t : Int) - (g.off + x) = g.kind.gdef.pl + 4 * (g.t : Int) - g.off - x
    omega
  show placeRow (g.shift x).left (partPieces ((g :: gs).map (Part.shift x))) i =
    placeRow g.left (partPieces (g :: gs)) (i - x)
  rw [el]
  exact key (g :: gs) g.left

theorem Part.shift_zero (q : Part) : q.shift 0 = q := by
  cases q
  simp [Part.shift]

theorem Part.shift_shift (q : Part) (x y : Int) : (q.shift x).shift y = q.shift (x + y) := by
  cases q
  simp only [Part.shift, Part.mk.injEq, true_and]
  omega

theorem Part.advanceN_add (m n : Nat) (q : Part) : (q.advanceN m).advanceN n = q.advanceN (m + n) := by
  induction m generalizing q with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    show (q.advance.advanceN m).advanceN n = q.advanceN (m + 1 + n)
    rw [ih, show m + 1 + n = (m + n) + 1 by omega]
    rfl

theorem Part.advance_shift (q : Part) (x : Int) : (q.shift x).advance = q.advance.shift x := by
  by_cases h : q.t + 1 < q.kind.returns.T
  · have a : (q.shift x).advance = ⟨q.kind, q.t + 1, h, q.off + x⟩ := dite_eq_left h
    have b : q.advance = ⟨q.kind, q.t + 1, h, q.off⟩ := dite_eq_left h
    rw [a, b]
    rfl
  · have a : (q.shift x).advance = ⟨q.kind, 0, q.kind.returns.pos, q.off + x + q.kind.returns.d⟩ := dite_eq_right h
    have b : q.advance = ⟨q.kind, 0, q.kind.returns.pos, q.off + q.kind.returns.d⟩ := dite_eq_right h
    rw [a, b]
    simp only [Part.shift, Part.mk.injEq, true_and]
    omega

theorem Part.advanceN_shift (n : Nat) (q : Part) (x : Int) : (q.shift x).advanceN n = (q.advanceN n).shift x := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    show (q.shift x).advance.advanceN n = (q.advance.advanceN n).shift x
    rw [Part.advance_shift, ih]

theorem Part.advanceN_cycle (q : Part) (h : ClusterKind q.kind) :
    q.advanceN clusterPeriod = q.shift GliderKind.Ebar.returns.d := by
  obtain ⟨h1, h2, h3⟩ := Part.advanceN_spec clusterPeriod q
  have hT := q.kind.returns.pos
  have e : q.kind.returns.T * (clusterPeriod / q.kind.returns.T) = clusterPeriod :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)
  have et : (q.t + clusterPeriod) % q.kind.returns.T = q.t := by
    conv => lhs; rw [← e]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.ht]
  have ed : (q.t + clusterPeriod) / q.kind.returns.T = clusterPeriod / q.kind.returns.T := by
    conv => lhs; rw [← e]
    rw [Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt q.ht, Nat.zero_add]
  apply Part.eq_of_key
  simp only [Part.key, Part.shift, h1, h2, h3, et, ed, h.2]

theorem Part.advanceN_cycles (q : Part) (h : ClusterKind q.kind) (p : Nat) :
    ∀ m : Nat, q.advanceN (p + clusterPeriod * m) = (q.advanceN p).shift (GliderKind.Ebar.returns.d * m)
  | 0 => by
    rw [Nat.mul_zero, Nat.add_zero, show (GliderKind.Ebar.returns.d * ((0 : Nat) : Int)) = 0 by simp,
      Part.shift_zero]
  | m + 1 => by
    have hk : ((q.advanceN p).shift (GliderKind.Ebar.returns.d * m)).kind = q.kind :=
      (Part.advanceN_spec p q).1
    rw [Nat.mul_succ, ← Nat.add_assoc, ← Part.advanceN_add, Part.advanceN_cycles q h p m,
      Part.advanceN_cycle _ (hk ▸ h), Part.shift_shift]
    congr 1
    push_cast
    rw [Int.mul_add, Int.mul_one]

theorem GliderKind.phase_return (k : GliderKind) : (4 * (k.returns.T : Int) + k.returns.d) % 14 = 0 := by
  cases k <;> decide

theorem Part.advance_sides (q : Part) :
    (q.advance.right - (q.right + 4)) % 14 = 0 ∧ (q.advance.left - (q.left + 4)) % 14 = 0 := by
  by_cases h : q.t + 1 < q.kind.returns.T
  · have a : q.advance = ⟨q.kind, q.t + 1, h, q.off⟩ := dite_eq_left h
    rw [a]
    simp only [Part.right, Part.left]
    omega
  · have a : q.advance = ⟨q.kind, 0, q.kind.returns.pos, q.off + q.kind.returns.d⟩ := dite_eq_right h
    have ht : q.t + 1 = q.kind.returns.T := by have := q.ht; omega
    have hr := GliderKind.phase_return q.kind
    rw [a]
    simp only [Part.right, Part.left]
    omega

theorem Part.advanceN_sides (n : Nat) (q : Part) :
    ((q.advanceN n).right - (q.right + 4 * n)) % 14 = 0 ∧ ((q.advanceN n).left - (q.left + 4 * n)) % 14 = 0 := by
  induction n generalizing q with
  | zero => simp [Part.advanceN]
  | succ n ih =>
    have a := Part.advance_sides q
    have b := ih q.advance
    show ((q.advance.advanceN n).right - _) % 14 = 0 ∧ ((q.advance.advanceN n).left - _) % 14 = 0
    omega

theorem block_pairs_advance (p : Nat) (l : List Part) (h : blockFitB l = true) :
    ∀ g ∈ (l.map (Part.advanceN p)).zip (l.map (Part.advanceN p)).tail, (g.1.right - g.2.left) % 14 = 0 := by
  have e : (l.map (Part.advanceN p)).tail = l.tail.map (Part.advanceN p) := by cases l <;> rfl
  intro g hg
  rw [e, List.zip_map] at hg
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hg
  unfold blockFitB at h
  rw [List.all_eq_true] at h
  have m := h (a, b) hab
  simp only [Bool.and_eq_true, beq_iff_eq] at m
  have x := (Part.advanceN_sides p a).1
  have y := (Part.advanceN_sides p b).2
  have m1 := m.1
  show ((a.advanceN p).right - (b.advanceN p).left) % 14 = 0
  omega

theorem gliderLine_cut_right_advanced (ph : Int) (p : Nat) (m : Part) (B : List Part) (i : Int) (A : List Part)
    (hA : ∀ a ∈ A, (a.advanceN p).hi ≤ i) (hfit : blockFitB (A ++ [m]) = true) :
    gliderLine ph (A.map (Part.advanceN p) ++ m.advanceN p :: B) i = gliderLine ph (m.advanceN p :: B) i := by
  have pairs := block_pairs_advance p (A ++ [m]) hfit
  rw [List.map_append, List.map_singleton] at pairs
  refine gliderLine_cut_right ph (m.advanceN p) B i (A.map (Part.advanceN p)) pairs ?_
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact hA b hb

theorem blockLeft_D_cycles (p k : Nat) : blockLeft .D (p + 30 * k) = blockLeft .D p - 8 * (k : Int) := by
  simp only [blockLeft]
  push_cast
  omega

theorem block_edge (b : Block) (hA : b ≠ .A) (hB : b ≠ .B) (p : Nat) :
    blockRight b p = blockShift b + blockLeft .D (p + blockOffset b) := by
  unfold blockShift
  cases b with
  | A => exact absurd rfl hA
  | B => exact absurd rfl hB
  | C => have e : blockOffset .C = 25 := rfl
         simp only [blockRight, blockLeft, blockR, blockr, e]; simp only [Int.natCast_add, Int.natCast_zero]; omega
  | D => have e : blockOffset .D = 13 := rfl
         simp only [blockRight, blockLeft, blockR, blockr, e]; simp only [Int.natCast_add, Int.natCast_zero]; omega
  | E => have e : blockOffset .E = 21 := rfl
         simp only [blockRight, blockLeft, blockR, blockr, e]; simp only [Int.natCast_add, Int.natCast_zero]; omega
  | F => have e : blockOffset .F = 15 := rfl
         simp only [blockRight, blockLeft, blockR, blockr, e]; simp only [Int.natCast_add, Int.natCast_zero]; omega
  | G => have e : blockOffset .G = 26 := rfl
         simp only [blockRight, blockLeft, blockR, blockr, e]; simp only [Int.natCast_add, Int.natCast_zero]; omega
  | H => have e : blockOffset .H = 22 := rfl
         simp only [blockRight, blockLeft, blockR, blockr, e]; simp only [Int.natCast_add, Int.natCast_zero]; omega
  | I => have e : blockOffset .I = 8 := rfl
         simp only [blockRight, blockLeft, blockR, blockr, e]; simp only [Int.natCast_add, Int.natCast_zero]; omega
  | J => have e : blockOffset .J = 14 := rfl
         simp only [blockRight, blockLeft, blockR, blockr, e]; simp only [Int.natCast_add, Int.natCast_zero]; omega
  | K => have e : blockOffset .K = 0 := rfl
         simp only [blockRight, blockLeft, blockR, blockr, e]; simp only [Int.natCast_add, Int.natCast_zero]; omega
  | L => have e : blockOffset .L = 29 := rfl
         simp only [blockRight, blockLeft, blockR, blockr, e]; simp only [Int.natCast_add, Int.natCast_zero]; omega

theorem blockLeft_lt_right (b : Block) (p : Nat) (hp : p < 30) : blockLeft b p < blockRight b p := by
  cases b <;> simp only [blockLeft, blockRight, blockR, blockr] <;> (try split) <;> (try split) <;> omega

theorem blockLeft_chain (b : Block) (hb : BlockDesign.ChainBlock b) (p : Nat) : blockLeft b p = blockLeft .D p := by
  obtain ⟨h1, h2, h3⟩ := hb
  cases b <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3

theorem part_mem_head (l : List Part) (x : Part) (h : l.head? = some x) : x ∈ l := by
  cases l with
  | nil => simp at h
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self

theorem blockMove_kind (b : Block) (q : Part) : (blockMove b q).kind = q.kind :=
  (Part.advanceN_spec (blockOffset b) q).1

namespace BlockDesign

variable (D : BlockDesign)

theorem gliders_split (b : Block) (h : D.BlockFits b) :
    D.gliders b = (D.gliders b).dropLast ++ [blockMove b blockSeam] ∧
      ∃ A, (D.gliders b).dropLast = blockSeam :: A := by
  have hl := h.last
  cases hg : (D.gliders b).getLast? with
  | none => rw [hg] at hl; simp at hl
  | some z =>
    rw [hg, Option.map_some, Option.some.injEq] at hl
    have ez := Part.eq_of_key hl
    obtain ⟨l, el⟩ := List.getLast?_eq_some_iff.mp hg
    refine ⟨by rw [el, List.dropLast_concat, ez], ?_⟩
    have h2 := h.two
    have h1 := h.first
    rw [el] at h2 h1 ⊢
    rw [List.dropLast_concat]
    cases l with
    | nil => simp at h2
    | cons a A =>
      simp only [List.cons_append, List.head?_cons, Option.map_some, Option.some.injEq] at h1
      exact ⟨A, by rw [Part.eq_of_key h1]⟩

theorem chain_head (hS : D.SeamSpacing) (bs : List Block) (hbs : ∀ b ∈ bs, ChainBlock b) :
    ∃ R, D.chain bs = blockSeam :: R := by
  cases bs with
  | nil => exact ⟨[], rfl⟩
  | cons b bs =>
    obtain ⟨-, A, hA⟩ := D.gliders_split b (hS b (hbs b List.mem_cons_self))
    exact ⟨_, by rw [chain, hA, List.cons_append]⟩

theorem chain_kinds (hS : D.SeamSpacing) :
    ∀ (bs : List Block), (∀ b ∈ bs, ChainBlock b) → ∀ g ∈ D.chain bs, ClusterKind g.kind
  | [], _, g, hg => by
    simp only [chain, List.mem_singleton] at hg
    subst hg
    exact clusterKind_Ebar
  | b :: bs, hbs, g, hg => by
    simp only [chain, List.mem_append, List.mem_map] at hg
    rcases hg with hg | ⟨x, hx, rfl⟩
    · exact (hS b (hbs b List.mem_cons_self)).kinds g (List.dropLast_subset _ hg)
    · rw [blockMove_kind]
      exact chain_kinds hS bs (fun y hy => hbs y (List.mem_cons_of_mem _ hy)) x hx

theorem second_glider (hS : D.SeamSpacing) (bs : List Block) (hbs : ∀ b ∈ bs, ChainBlock b)
    (g : Part) (hg : (D.chain bs).tail.head? = some g) (p : Nat) (hp : p < 30) :
    blockLeft .D p ≤ (g.advanceN p).lo := by
  cases bs with
  | nil => simp [chain] at hg
  | cons c cs =>
    have hc := hbs c List.mem_cons_self
    have hf := hS c hc
    obtain ⟨es, A, hA⟩ := D.gliders_split c hf
    obtain ⟨R, hR⟩ := D.chain_head hS cs (fun y hy => hbs y (List.mem_cons_of_mem _ hy))
    have eh : (D.gliders c).tail.head? = some g := by
      rw [chain, hA, hR] at hg
      rw [es, hA]
      cases A with
      | nil => simpa using hg
      | cons a A => simpa using hg
    have hmem : g ∈ (D.gliders c).tail := part_mem_head _ _ eh
    have hcl := hf.clear
    simp only [blockClearB, List.all_eq_true, Bool.and_eq_true, List.mem_range, decide_eq_true_eq] at hcl
    rw [← blockLeft_chain c hc]
    exact (hcl p hp).2 g hmem

theorem block_glue (hS : D.SeamSpacing) (b : Block) (bs : List Block) (hbs : ∀ x ∈ bs, ChainBlock x)
    (A : List Part) (hsplit : D.gliders b = A ++ [blockMove b blockSeam]) (hfit : blockFitB (D.gliders b) = true)
    (hbA : b ≠ .A) (hbB : b ≠ .B) (p p' k n : Nat) (hp : blockOffset b + p = p' + 30 * k) (hp' : p' < 30)
    (hwidth : blockLeft b p ≤ blockRight b p) (hclear : ∀ a ∈ A, (a.advanceN p).hi ≤ blockRight b p)
    (rows : List Bool) (ih : rows = spatial (lineAt (D.chain bs) p') (blockLeft .D p') n) :
    D.blockRow b p ++ rows =
      spatial (lineAt (D.chain (b :: bs)) p) (blockLeft b p)
        ((blockRight b p - blockLeft b p).toNat + n) := by
  obtain ⟨R, hR⟩ := D.chain_head hS bs hbs
  have hd : (D.gliders b).dropLast = A := by rw [hsplit, List.dropLast_concat]
  have hchain : D.chain (b :: bs) = A ++ (D.chain bs).map (blockMove b) := by rw [chain, hd]
  have hmap : (D.chain (b :: bs)).map (Part.advanceN p) =
      A.map (Part.advanceN p) ++ (blockMove b blockSeam).advanceN p ::
        (R.map (blockMove b)).map (Part.advanceN p) := by
    rw [hchain, hR, List.map_append, List.map_cons, List.map_cons]
  have hW : blockLeft b p + ((blockRight b p - blockLeft b p).toNat : Int) = blockRight b p := by omega
  have hd8 : GliderKind.Ebar.returns.d = -8 := rfl
  have hper : clusterPeriod = 30 := rfl
  have moved : ∀ g : Part, ClusterKind g.kind →
      (blockMove b g).advanceN p = (g.advanceN p').shift (blockShift b - 8 * (k : Int)) := by
    intro g hg
    unfold blockMove
    rw [Part.advanceN_shift, Part.advanceN_add, show blockOffset b + p = p' + clusterPeriod * k by rw [hper]; exact hp,
      Part.advanceN_cycles g hg p' k, Part.shift_shift, hd8]
    congr 1
    omega
  have hedge : blockRight b p = blockShift b + blockLeft .D p' - 8 * (k : Int) := by
    rw [block_edge b hbA hbB p, Nat.add_comm p, hp, blockLeft_D_cycles]
    omega
  have hB : ∀ h, ((R.map (blockMove b)).map (Part.advanceN p)).head? = some h → blockRight b p ≤ h.lo := by
    intro h hh
    simp only [List.head?_map, Option.map_map, Option.map_eq_some_iff, Function.comp] at hh
    obtain ⟨g, hg, rfl⟩ := hh
    have htail : (D.chain bs).tail.head? = some g := by rw [hR]; exact hg
    have hge := D.second_glider hS bs hbs g htail p' hp'
    have hk : ClusterKind g.kind :=
      D.chain_kinds hS bs hbs g (by rw [hR]; exact List.mem_cons_of_mem _ (part_mem_head _ _ hg))
    rw [moved g hk]
    have hlo : ((g.advanceN p').shift (blockShift b - 8 * (k : Int))).lo =
        (g.advanceN p').lo + (blockShift b - 8 * (k : Int)) := by
      show (g.advanceN p').entry.1 + ((g.advanceN p').off + _) = (g.advanceN p').entry.1 + (g.advanceN p').off + _
      omega
    rw [hlo]
    omega
  rw [spatial_add, ih]
  congr 1
  · unfold blockRow
    apply spatial_congr
    intro i _ hi
    unfold lineAt
    rw [hmap, hsplit, List.map_append, List.map_singleton]
    exact (gliderLine_cut_left _ _ _ _ i (fun h hh => by have := hB h hh; omega)).symm
  · rw [hW]
    have right : ∀ i, blockRight b p ≤ i →
        lineAt (D.chain (b :: bs)) p i = lineAt (D.chain bs) p' (i - (blockShift b - 8 * (k : Int))) := by
      intro i hi
      have hfit' : blockFitB (A ++ [blockMove b blockSeam]) = true := hsplit ▸ hfit
      unfold lineAt
      rw [hmap, gliderLine_cut_right_advanced _ p _ _ i A (fun a ha => by have := hclear a ha; omega) hfit']
      have e : (blockMove b blockSeam).advanceN p :: (R.map (blockMove b)).map (Part.advanceN p) =
          ((D.chain bs).map (Part.advanceN p')).map (Part.shift (blockShift b - 8 * (k : Int))) := by
        show ((blockSeam :: R).map (blockMove b)).map (Part.advanceN p) = _
        rw [← hR, List.map_map, List.map_map]
        apply List.map_congr_left
        intro g hg
        exact moved g (D.chain_kinds hS bs hbs g hg)
      rw [e, hR, List.map_cons, gliderLine_shift]
      rfl
    have moved_row := spatial_congr (lineAt (D.chain (b :: bs)) p)
      (fun i => lineAt (D.chain bs) p' (i - (blockShift b - 8 * (k : Int)))) (blockRight b p) n
      (fun i hi _ => right i hi)
    rw [moved_row, spatial_shift (lineAt (D.chain bs) p')]
    congr 1
    omega

theorem walk_is_chain (hS : D.SeamSpacing) {T : BlockTable} (hT : D.table = some T) :
    ∀ (bs : List Block), (∀ b ∈ bs, ChainBlock b) → ∀ p, p < 30 →
      ∃ n, (T.walkRight bs p).1.flatten = spatial (lineAt (D.chain bs) p) (blockLeft .D p) n
  | [], _, p, _ => ⟨0, rfl⟩
  | b :: bs, hbs, p, hp => by
    have hb := hbs b List.mem_cons_self
    have hbs' : ∀ x ∈ bs, ChainBlock x := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    have hf := hS b hb
    have hc : b.cycle = 30 := by
      obtain ⟨h1, h2, h3⟩ := hb
      cases b <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
    obtain ⟨n, ih⟩ := walk_is_chain hS hT bs hbs' ((p + blockOffset b) % 30) (Nat.mod_lt _ (by omega))
    refine ⟨(blockRight b p - blockLeft b p).toNat + n, ?_⟩
    have hrow : (T.data b).row p = D.blockRow b p := by
      rw [D.data_of_table hT]
      show D.blockRow b (p % b.cycle) = _
      rw [hc, Nat.mod_eq_of_lt hp]
    have hph : (T.data b).phaseRight p = (p + blockOffset b) % 30 := by
      rw [D.data_of_table hT]
      show (p + blockOffset b) % b.cycle = _
      rw [hc]
    have hcl := hf.clear
    simp only [blockClearB, List.all_eq_true, Bool.and_eq_true, List.mem_range, decide_eq_true_eq] at hcl
    have e : (T.walkRight (b :: bs) p).1.flatten =
        D.blockRow b p ++ (T.walkRight bs ((p + blockOffset b) % 30)).1.flatten := by
      show ((T.data b).row p :: (T.walkRight bs ((T.data b).phaseRight p)).1).flatten = _
      rw [List.flatten_cons, hrow, hph]
    rw [e, ← blockLeft_chain b hb]
    exact D.block_glue hS b bs hbs' _ (D.gliders_split b hf).1 hf.fit hb.1 hb.2.1 p ((p + blockOffset b) % 30)
      ((p + blockOffset b) / 30) n (by omega) (Nat.mod_lt _ (by omega))
      (Int.le_of_lt (blockLeft_lt_right b p hp)) (hcl p hp).1 _ ih

theorem seamsJoin_of_spacing (hS : D.SeamSpacing) : D.SeamsJoin := by
  intro T hT bs hbs p hp
  obtain ⟨n, h⟩ := D.walk_is_chain hS hT bs hbs p hp
  have hl : (T.walkRight bs p).1.flatten.length = n := by rw [h, spatial_length]
  rw [hl]
  exact h

theorem walkRight_mod {T : BlockTable} (hT : D.table = some T) :
    ∀ (bs : List Block), (∀ b ∈ bs, ChainBlock b) → ∀ p,
      (T.walkRight bs p).1 = (T.walkRight bs (p % 30)).1
  | [], _, _ => rfl
  | b :: bs, hbs, p => by
    have hc : b.cycle = 30 := by
      obtain ⟨h1, h2, h3⟩ := hbs b List.mem_cons_self
      cases b <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
    have er : ∀ q, (T.data b).row q = D.blockRow b (q % 30) := by
      intro q; rw [D.data_of_table hT]; show D.blockRow b (q % b.cycle) = _; rw [hc]
    have ep : ∀ q, (T.data b).phaseRight q = (q + blockOffset b) % 30 := by
      intro q; rw [D.data_of_table hT]; show (q + blockOffset b) % b.cycle = _; rw [hc]
    show (T.data b).row p :: (T.walkRight bs ((T.data b).phaseRight p)).1 =
      (T.data b).row (p % 30) :: (T.walkRight bs ((T.data b).phaseRight (p % 30))).1
    simp only [er, ep, Nat.mod_mod, Nat.mod_add_mod]

theorem walkRight_repeat {T : BlockTable} (hT : D.table = some T) (X : List Block) (hX : ∀ b ∈ X, ChainBlock b)
    (p : Nat) (hend : T.endR X p % 30 = p % 30) :
    ∀ n, (T.walkRight (List.replicate n X).flatten p).1.flatten =
      (List.replicate n (T.walkRight X p).1.flatten).flatten
  | 0 => rfl
  | n + 1 => by
    have hXn : ∀ b ∈ (List.replicate n X).flatten, ChainBlock b := by
      intro b hb
      simp only [List.mem_flatten, List.mem_replicate] at hb
      obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
      exact hX b hl
    rw [List.replicate_succ, List.flatten_cons, T.walkRight_append]
    show ((T.walkRight X p).1 ++ (T.walkRight (List.replicate n X).flatten (T.endR X p)).1).flatten = _
    rw [List.flatten_append, D.walkRight_mod hT _ hXn (T.endR X p), hend, ← D.walkRight_mod hT _ hXn p,
      walkRight_repeat hT X hX p hend n, List.replicate_succ, List.flatten_cons]

theorem centre_is_chain (hS : D.SeamSpacing) (hC : D.gliders .C = [blockMove .C blockSeam])
    {T : BlockTable} (hT : D.table = some T) (bs : List Block) (hbs : ∀ b ∈ bs, ChainBlock b) :
    ∃ n, T.rowC ++ (T.walkRight bs T.phaseRightOfC).1.flatten =
      spatial (lineAt (D.chain (.C :: bs)) 48) (blockLeft .C 48) n := by
  obtain ⟨h1, h2, -⟩ := D.rowC_of_table hT
  obtain ⟨n, ih⟩ := D.walk_is_chain hS hT bs hbs 13 (by omega)
  refine ⟨(blockRight .C 48 - blockLeft .C 48).toNat + n, ?_⟩
  rw [h1, h2]
  refine D.block_glue hS .C bs hbs [] hC ?_ (by decide) (by decide) 48 13 2 n rfl (by omega)
    (by decide) (fun a ha => by simp at ha) _ ih
  rw [hC]
  rfl

end BlockDesign

theorem movingDataBlocks_chain (tape : List Sym) : ∀ b ∈ movingDataBlocks tape, BlockDesign.ChainBlock b := by
  induction tape with
  | nil => simp [movingDataBlocks]
  | cons s t ih =>
    cases s <;> simp only [movingDataBlocks, List.mem_cons] <;> intro b hb <;>
      rcases hb with rfl | rfl | hb <;> first | exact ih b hb | exact ⟨by decide, by decide, by decide⟩

theorem centralBlocks_tail_chain (tape : List Sym) : ∀ b ∈ (centralBlocks tape).tail, BlockDesign.ChainBlock b := by
  intro b hb
  simp only [centralBlocks, List.tail_cons, List.mem_append] at hb
  rcases hb with hb | hb
  · exact movingDataBlocks_chain tape b (List.dropLast_subset _ hb)
  · split at hb
    · simp at hb
    · simp only [List.mem_singleton] at hb; subst hb; exact ⟨by decide, by decide, by decide⟩

theorem appendantBlocks_chain (a : List Sym) : ∀ b ∈ appendantBlocks a, BlockDesign.ChainBlock b := by
  have hc : ∀ b : Block, b = .I ∨ b = .J ∨ b = .K ∨ b = .H → BlockDesign.ChainBlock b := by
    intro b hb; rcases hb with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  unfold appendantBlocks
  split
  · intro b hb; simp at hb; subst hb; exact ⟨by decide, by decide, by decide⟩
  · split
    · rename_i rest h
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · exact hc _ (by simp)
      · exact hc _ (by simp)
      · have hm := h.symm ▸ (show b ∈ Block.I :: rest by simp [hb])
        simp only [List.mem_flatMap] at hm
        obtain ⟨s, -, hs⟩ := hm
        cases s <;> simp at hs <;> rcases hs with rfl | rfl <;> exact hc _ (by simp)
    · intro b hb
      simp only [List.mem_flatMap] at hb
      obtain ⟨s, -, hs⟩ := hb
      cases s <;> simp at hs <;> rcases hs with rfl | rfl <;> exact hc _ (by simp)

theorem rightBlocks_chain (apps : List (List Sym)) (right : List Block) (h : rightBlocks apps = some right) :
    ∀ b ∈ right, BlockDesign.ChainBlock b := by
  unfold rightBlocks at h
  split at h
  · rename_i rest hr
    simp only [Option.some.injEq] at h; subst h
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · have : b ∈ apps.flatMap appendantBlocks := by rw [hr]; simp [hb]
      simp only [List.mem_flatMap] at this
      obtain ⟨a, -, ha⟩ := this
      exact appendantBlocks_chain a b ha
    · exact ⟨by decide, by decide, by decide⟩
  · simp at h

end Rule110
