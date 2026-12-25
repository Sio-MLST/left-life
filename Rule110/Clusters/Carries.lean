import Rule110.Clusters.Chain
import Rule110.Clusters.Kinds
import Rule110.Collisions.Instances
import Rule110.Ether.Tiling

namespace Rule110

def Block.cluster : Block → Option Cluster
  | .B => some .ossifier | .E => some (.movingData .N) | .F => some (.movingData .Y) | .G => some .preparedLeader
  | .H => some .primaryComponent | .I | .J => some .standardComponent | .K => some .rawLeader
  | .L => some .rawShortLeader | _ => none

def Part.toPlaced (q : Part) : PlacedGlider := ⟨q.kind, q.t, q.ht, q.off⟩

theorem Part.toPlaced_leftPhase (q : Part) : q.toPlaced.leftPhase = q.left := rfl

theorem Part.toPlaced_rightPhase (q : Part) : q.toPlaced.rightPhase = q.right := rfl

theorem Part.toPlaced_entry (q : Part) : q.toPlaced.entry = q.entry := rfl

def blockPhase (q : Nat) : Int := 1 + 4 * (q : Int) + blockRight .A q

def BlockDesign.leftParts (D : BlockDesign) : List Block → Nat → Int → List Part → List Part
  | [], _, _, gs => gs
  | b :: bs, q, e, gs =>
    D.leftParts bs ((q + D.leftOffset b) % 3) (e - (blockRight b q - blockLeft b q))
      ((D.gliders b).map (fun g => (g.advanceN q).shift (e - blockRight b q)) ++ gs)

def LeftInv (gs : List Part) (q : Nat) (e : Int) : Prop :=
  ∃ g rest, gs = g :: rest ∧ e ≤ g.lo ∧ (g.left + e - blockPhase q) % 14 = 0

def blockLeftB (q : Nat) : Bool :=
  let a := (blockA4 1 17).advanceN q
  decide (blockLeft .B q ≤ a.lo) && decide (a.hi ≤ blockRight .B q) &&
    (a.right + blockRight .B q - blockPhase q) % 14 == 0 &&
    (a.left + blockLeft .B q - blockPhase ((q + 1) % 3)) % 14 == 0

theorem block_left_B : ∀ q, q < 3 → blockLeftB q = true := by decide +kernel

def blockStartSeam : Part := (blockMove .C blockSeam).advanceN 48

theorem block_left_C :
    blockLeft .C 48 ≤ blockStartSeam.lo ∧ (blockStartSeam.left + blockLeft .C 48 - blockPhase 0) % 14 = 0 := by
  decide +kernel

theorem block_left_step (b : Block) (hb : b = .A ∨ b = .B) (q : Nat) (hq : q < 3) (e : Int) (gs : List Part)
    (h : LeftInv gs q e) (n : Nat) :
    blockDesign.blockRow b q ++ spatial (gliderLine 0 gs) e n =
        spatial (gliderLine 0 ((blockDesign.gliders b).map (fun g => (g.advanceN q).shift (e - blockRight b q)) ++ gs))
          (e - (blockRight b q - blockLeft b q)) ((blockRight b q - blockLeft b q).toNat + n) ∧
      LeftInv ((blockDesign.gliders b).map (fun g => (g.advanceN q).shift (e - blockRight b q)) ++ gs)
        ((q + blockDesign.leftOffset b) % 3) (e - (blockRight b q - blockLeft b q)) := by
  obtain ⟨g, rest, rfl, hlo, hph⟩ := h
  have hlt := blockLeft_lt_right b q (by omega)
  have hW : e - (blockRight b q - blockLeft b q) + ((blockRight b q - blockLeft b q).toNat : Int) = e := by omega
  rw [spatial_add, hW]
  rcases hb with rfl | rfl
  · have hw : blockRight .A q - blockLeft .A q = 28 := by simp only [blockRight, blockLeft]; omega
    have h0 : blockDesign.leftOffset .A = 0 := rfl
    have hg : blockDesign.gliders .A = [] := rfl
    rw [hg, h0, Nat.add_zero, Nat.mod_eq_of_lt hq, List.map_nil, List.nil_append]
    unfold blockPhase at hph
    refine ⟨?_, g, rest, rfl, by omega, by unfold blockPhase; omega⟩
    congr 1
    have cells : ∀ i, e - (blockRight .A q - blockLeft .A q) ≤ i →
        i < e - (blockRight .A q - blockLeft .A q) + ((blockRight .A q - blockLeft .A q).toNat : Int) →
        gliderLine 0 (g :: rest) i =
          etherAt (1 + 4 * (q : Int)) (i - (e - (blockRight .A q - blockLeft .A q) - blockLeft .A q)) := by
      intro i _ hi
      rw [gliderLine_before _ _ _ _ (show i < g.lo by omega)]
      show etherRow (i + g.left) =
        etherRow (i - (e - (blockRight .A q - blockLeft .A q) - blockLeft .A q) + (1 + 4 * (q : Int)))
      apply etherRow_congr
      omega
    rw [spatial_congr (gliderLine 0 (g :: rest))
        (fun i => etherAt (1 + 4 * (q : Int)) (i - (e - (blockRight .A q - blockLeft .A q) - blockLeft .A q))) _ _ cells,
      spatial_shift (etherAt (1 + 4 * (q : Int))),
      show e - (blockRight .A q - blockLeft .A q) - (e - (blockRight .A q - blockLeft .A q) - blockLeft .A q) =
        blockLeft .A q by omega]
    rfl
  · have h1 : blockDesign.leftOffset .B = 1 := rfl
    have hg : blockDesign.gliders .B = [blockA4 1 17] := rfl
    have facts := block_left_B q hq
    simp only [blockLeftB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at facts
    obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := facts
    rw [hg, h1, List.map_singleton, List.singleton_append]
    generalize ha : (blockA4 1 17).advanceN q = a at f1 f2 f3 f4 ⊢
    have alo : (a.shift (e - blockRight .B q)).lo = a.lo + (e - blockRight .B q) := by
      show a.entry.1 + (a.off + (e - blockRight .B q)) = a.entry.1 + a.off + (e - blockRight .B q)
      omega
    have ahi : (a.shift (e - blockRight .B q)).hi = a.hi + (e - blockRight .B q) := by
      unfold Part.hi
      rw [alo]
      show a.lo + (e - blockRight .B q) + (a.entry.2.2 : Int) = a.lo + (a.entry.2.2 : Int) + (e - blockRight .B q)
      omega
    have ar : (a.shift (e - blockRight .B q)).right = a.right - (e - blockRight .B q) := by
      show a.kind.gdef.pr + 4 * (a.t : Int) - (a.off + (e - blockRight .B q)) =
        a.kind.gdef.pr + 4 * (a.t : Int) - a.off - (e - blockRight .B q)
      omega
    have al : (a.shift (e - blockRight .B q)).left = a.left - (e - blockRight .B q) := by
      show a.kind.gdef.pl + 4 * (a.t : Int) - (a.off + (e - blockRight .B q)) =
        a.kind.gdef.pl + 4 * (a.t : Int) - a.off - (e - blockRight .B q)
      omega
    refine ⟨?_, a.shift (e - blockRight .B q), g :: rest, rfl, by omega, by rw [al]; omega⟩
    congr 1
    · have left : ∀ i, e - (blockRight .B q - blockLeft .B q) ≤ i →
          i < e - (blockRight .B q - blockLeft .B q) + ((blockRight .B q - blockLeft .B q).toNat : Int) →
          gliderLine 0 (a.shift (e - blockRight .B q) :: g :: rest) i =
            gliderLine 0 [a] (i - (e - blockRight .B q)) := by
        intro i _ hi
        have c := gliderLine_cut_left 0 [] (a.shift (e - blockRight .B q)) (g :: rest) i (fun x hx => by
          simp only [List.head?_cons, Option.some.injEq] at hx
          subst hx
          omega)
        rw [List.nil_append, List.nil_append] at c
        rw [c]
        exact gliderLine_shift 0 _ a [] i
      rw [spatial_congr (gliderLine 0 (a.shift (e - blockRight .B q) :: g :: rest))
          (fun i => gliderLine 0 [a] (i - (e - blockRight .B q))) _ _ left, spatial_shift (gliderLine 0 [a]),
        show e - (blockRight .B q - blockLeft .B q) - (e - blockRight .B q) = blockLeft .B q by omega]
      unfold BlockDesign.blockRow lineAt
      rw [hg, List.map_singleton, ha]
      rfl
    · apply spatial_congr
      intro i hi _
      have c := gliderLine_cut_right 0 g rest i [a.shift (e - blockRight .B q)]
        (fun x hx => by
          simp only [List.cons_append, List.nil_append, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
            List.mem_singleton] at hx
          subst hx
          show ((a.shift (e - blockRight .B q)).right - g.left) % 14 = 0
          rw [ar]
          omega)
        (fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx
          omega)
      exact c.symm

theorem BlockTable.walkLeft_append (T : BlockTable) (a b : List Block) (p : Nat) :
    T.walkLeft (a ++ b) p = ((T.walkLeft a p).1 ++ (T.walkLeft b (T.endL a p)).1, T.endL (a ++ b) p) := by
  induction a generalizing p with
  | nil =>
    show T.walkLeft b p = ([] ++ (T.walkLeft b p).1, T.endL b p)
    rw [List.nil_append, T.walkLeft_eq]
  | cons x a ih => simp [BlockTable.walkLeft, BlockTable.endL, ih]

theorem block_left_row {T : BlockTable} (hT : blockDesign.table = some T) (b : Block) (hb : b = .A ∨ b = .B)
    (p : Nat) :
    (T.data b).row p = blockDesign.blockRow b (p % 3) ∧
      (T.data b).phaseLeft p = (p + blockDesign.leftOffset b) % 3 := by
  have hc : b.cycle = 3 := by rcases hb with rfl | rfl <;> rfl
  rw [blockDesign.data_of_table hT]
  refine ⟨?_, ?_⟩
  · show blockDesign.blockRow b (p % b.cycle) = _
    rw [hc]
  · show (p + blockDesign.leftOffset b) % b.cycle = _
    rw [hc]

theorem block_left_chain {T : BlockTable} (hT : blockDesign.table = some T) :
    ∀ (bs : List Block), (∀ b ∈ bs, b = .A ∨ b = .B) → ∀ (q : Nat), q < 3 → ∀ (e : Int) (gs : List Part),
      LeftInv gs q e → ∀ n : Nat,
      (T.walkLeft bs q).1.reverse.flatten ++ spatial (gliderLine 0 gs) e n =
        spatial (gliderLine 0 (blockDesign.leftParts bs q e gs))
          (e - ((T.walkLeft bs q).1.reverse.flatten.length : Int))
          ((T.walkLeft bs q).1.reverse.flatten.length + n)
  | [], _, q, _, e, gs, _, n => by
    simp [BlockTable.walkLeft, BlockDesign.leftParts]
  | b :: bs, hbs, q, hq, e, gs, h, n => by
    have hb := hbs b List.mem_cons_self
    obtain ⟨step, inv⟩ := block_left_step b hb q hq e gs h n
    obtain ⟨er, ep⟩ := block_left_row hT b hb q
    rw [Nat.mod_eq_of_lt hq] at er
    have ih := block_left_chain hT bs (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
      ((q + blockDesign.leftOffset b) % 3) (Nat.mod_lt _ (by omega)) _ _ inv
      ((blockRight b q - blockLeft b q).toNat + n)
    have hlt := blockLeft_lt_right b q (by omega)
    have hlen : (blockDesign.blockRow b q).length = (blockRight b q - blockLeft b q).toNat := spatial_length _ _ _
    have e1 : (T.walkLeft (b :: bs) q).1.reverse.flatten =
        (T.walkLeft bs ((q + blockDesign.leftOffset b) % 3)).1.reverse.flatten ++ blockDesign.blockRow b q := by
      show ((T.data b).row q :: (T.walkLeft bs ((T.data b).phaseLeft q)).1).reverse.flatten = _
      rw [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, er, ep]
    rw [e1, List.append_assoc, step, ih, List.length_append, hlen]
    show _ = spatial (gliderLine 0 (blockDesign.leftParts bs ((q + blockDesign.leftOffset b) % 3)
      (e - (blockRight b q - blockLeft b q))
      ((blockDesign.gliders b).map (fun g => (g.advanceN q).shift (e - blockRight b q)) ++ gs))) _ _
    congr 1 <;> omega

theorem walkLeft_mod {T : BlockTable} (hT : blockDesign.table = some T) :
    ∀ (bs : List Block), (∀ b ∈ bs, b = .A ∨ b = .B) → ∀ p, (T.walkLeft bs p).1 = (T.walkLeft bs (p % 3)).1
  | [], _, _ => rfl
  | b :: bs, hbs, p => by
    have hb := hbs b List.mem_cons_self
    show (T.data b).row p :: (T.walkLeft bs ((T.data b).phaseLeft p)).1 =
      (T.data b).row (p % 3) :: (T.walkLeft bs ((T.data b).phaseLeft (p % 3))).1
    rw [(block_left_row hT b hb p).1, (block_left_row hT b hb p).2, (block_left_row hT b hb (p % 3)).1,
      (block_left_row hT b hb (p % 3)).2, Nat.mod_mod, Nat.mod_add_mod]

theorem walkLeft_repeat {T : BlockTable} (hT : blockDesign.table = some T) (Y : List Block)
    (hY : ∀ b ∈ Y, b = .A ∨ b = .B) (hend : T.endL Y 0 % 3 = 0) :
    ∀ n, (T.walkLeft (List.replicate n Y).flatten 0).1.reverse.flatten =
      (List.replicate n (T.walkLeft Y 0).1.reverse.flatten).flatten
  | 0 => rfl
  | n + 1 => by
    have hYn : ∀ b ∈ (List.replicate n Y).flatten, b = .A ∨ b = .B := by
      intro b hb
      simp only [List.mem_flatten, List.mem_replicate] at hb
      obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
      exact hY b hl
    rw [List.replicate_succ, List.flatten_cons, T.walkLeft_append]
    show ((T.walkLeft Y 0).1 ++ (T.walkLeft (List.replicate n Y).flatten (T.endL Y 0)).1).reverse.flatten = _
    rw [List.reverse_append, List.flatten_append, walkLeft_mod hT _ hYn (T.endL Y 0), hend,
      walkLeft_repeat hT Y hY hend n, List.replicate_succ', List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil]

theorem BlockTable.compile_centre (T : BlockTable) (apps : List (List Sym)) (tape : List Sym) (r : InitialRow)
    (hr : T.compile apps tape = some r) :
    r.centre = T.rowC ++ (T.walkRight (centralBlocks tape).tail T.phaseRightOfC).1.flatten := by
  unfold BlockTable.compile at hr
  split at hr
  · simp at hr
  · rename_i right _
    generalize T.walkRight (centralBlocks tape).tail T.phaseRightOfC = w at hr ⊢
    obtain ⟨rows, p⟩ := w
    simp only at hr
    split at hr
    · rename_i rr lr _ _
      split at hr
      · simp at hr
      · split at hr
        · simp at hr
        · simp only [Option.some.injEq] at hr; subst hr; rfl
    · simp at hr

theorem BlockTable.compile_sides (T : BlockTable) (apps : List (List Sym)) (tape : List Sym) (r : InitialRow)
    (hr : T.compile apps tape = some r) :
    ∃ right rr lr, rightBlocks apps = some right ∧
      T.periodic BlockTable.walkRight right (T.walkRight (centralBlocks tape).tail T.phaseRightOfC).2 = some rr ∧
      T.periodic BlockTable.walkLeft (leftBlocks (leftV apps)).reverse T.phaseLeftOfC = some lr ∧
      r.right = rr.flatten ∧ r.left = lr.reverse.flatten := by
  unfold BlockTable.compile at hr
  cases hright : rightBlocks apps with
  | none => simp [hright] at hr
  | some right =>
    rw [hright] at hr
    simp only at hr
    generalize T.walkRight (centralBlocks tape).tail T.phaseRightOfC = w at hr ⊢
    obtain ⟨rows, p⟩ := w
    simp only at hr ⊢
    split at hr
    · rename_i rr lr h1 h2
      split at hr
      · simp at hr
      · split at hr
        · simp at hr
        · simp only [Option.some.injEq] at hr
          subst hr
          exact ⟨right, rr, lr, rfl, h1, h2, rfl, by simp [List.flatMap_def]⟩
    · simp at hr

theorem block_mem_head (l : List Block) (x : Block) (h : l.head? = some x) : x ∈ l := by
  cases l with
  | nil => simp at h
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self

def CarriesClusters (apps : List (List Sym)) (tape : List Sym) (r : InitialRow) : Prop :=
  ∃ (right X Y : List Block), rightBlocks apps = some right ∧
    (∃ k, 0 < k ∧ X = (List.replicate k right).flatten) ∧
    (∃ k, 0 < k ∧ Y = (List.replicate k (leftBlocks (leftV apps)).reverse).flatten) ∧
    ∀ n m : Nat,
      (List.replicate n r.left).flatten ++ r.centre ++ (List.replicate m r.right).flatten =
        spatial
          (gliderLine 0 (blockDesign.leftParts (List.replicate n Y).flatten 0 (blockLeft .C 48)
            ((blockDesign.chain (.C :: ((centralBlocks tape).tail ++ (List.replicate m X).flatten))).map
              (Part.advanceN 48))))
          (blockLeft .C 48 - ((List.replicate n r.left).flatten.length : Int))
          ((List.replicate n r.left).flatten ++ r.centre ++ (List.replicate m r.right).flatten).length

theorem carries_clusters (hS : blockDesign.SeamSpacing) (hC : blockDesign.gliders .C = [blockMove .C blockSeam])
    {T : BlockTable} (hT : blockDesign.table = some T) (apps : List (List Sym)) (tape : List Sym)
    (r : InitialRow) (hr : T.compile apps tape = some r) : CarriesClusters apps tape r := by
  obtain ⟨right, rr, lr, hright, hrr, hlr, er, el⟩ := T.compile_sides apps tape r hr
  have hrc := rightBlocks_chain _ right hright
  have hcen := centralBlocks_tail_chain tape
  obtain ⟨-, hpR, hpL⟩ := blockDesign.rowC_of_table hT
  have hne : right ≠ [] := by
    intro h; subst h; unfold rightBlocks at hright; split at hright <;> simp at hright
  generalize hseq : (leftBlocks (leftV apps)).reverse = seq at hlr
  have hseqAB : ∀ b ∈ seq, b = .A ∨ b = .B := by
    intro b hb
    rw [← hseq] at hb
    cases b <;> simp [leftBlocks, List.mem_replicate] at hb ⊢
  have hhead : seq.head? = some .B := by
    rw [← hseq]; simp [leftBlocks]
  have hPR : ∀ b0, right.head? = some b0 → (T.data b0).period = 30 := by
    intro b0 h0
    obtain ⟨h1, h2, h3⟩ := hrc b0 (block_mem_head right b0 h0)
    rw [blockDesign.data_of_table hT]
    cases b0 <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
  have hPL : (T.data .B).period = 3 := by rw [blockDesign.data_of_table hT]; rfl
  cases hhr : right.head? with
  | none => simp [hne] at hhr
  | some b0 =>
  unfold BlockTable.periodic at hrr hlr
  simp only [hhr, hPR b0 hhr] at hrr
  simp only [hhead, hPL] at hlr
  obtain ⟨k, hk, hR, hRend⟩ := T.periodicAux_spec BlockTable.walkRight T.endR
    (fun a b p => T.walkRight_append a b p) (fun a p => T.walkRight_snd a p) (fun _ => rfl)
    (fun a b p => T.endR_append a b p) right _ _ _ _ rr hrr
  obtain ⟨j, hj, hL, hLend⟩ := T.periodicAux_spec BlockTable.walkLeft T.endL
    (fun a b p => T.walkLeft_append a b p) (fun a p => by rw [T.walkLeft_eq]) (fun _ => rfl)
    (fun a b p => T.endL_append a b p) seq _ _ _ _ lr hlr
  rw [hpL] at hL hLend
  generalize hX : (List.replicate k right).flatten = X at hR hRend
  generalize hY : (List.replicate j seq).flatten = Y at hL hLend
  have hXc : ∀ b ∈ X, BlockDesign.ChainBlock b := by
    intro b hb
    rw [← hX] at hb
    simp only [List.mem_flatten, List.mem_replicate] at hb
    obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
    exact hrc b hl
  have hYab : ∀ b ∈ Y, b = .A ∨ b = .B := by
    intro b hb
    rw [← hY] at hb
    simp only [List.mem_flatten, List.mem_replicate] at hb
    obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
    exact hseqAB b hl
  refine ⟨right, X, Y, hright, ⟨k, hk, hX.symm⟩, ⟨j, hj, by rw [hseq, hY]⟩, fun n m => ?_⟩
  have hrleft : r.left = (T.walkLeft Y 0).1.reverse.flatten := by rw [el, hL]
  have hrright : r.right = (T.walkRight X (T.walkRight (centralBlocks tape).tail T.phaseRightOfC).2).1.flatten := by
    rw [er, hR]
  have hleft : (List.replicate n r.left).flatten =
      (T.walkLeft (List.replicate n Y).flatten 0).1.reverse.flatten := by
    rw [walkLeft_repeat hT Y hYab (by rw [hLend]) n, hrleft]
  have hXm : ∀ b ∈ (List.replicate m X).flatten, BlockDesign.ChainBlock b := by
    intro b hb
    simp only [List.mem_flatten, List.mem_replicate] at hb
    obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
    exact hXc b hl
  have hall : ∀ b ∈ (centralBlocks tape).tail ++ (List.replicate m X).flatten, BlockDesign.ChainBlock b := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hcen b hb
    · exact hXm b hb
  have hright' : r.centre ++ (List.replicate m r.right).flatten =
      T.rowC ++ (T.walkRight ((centralBlocks tape).tail ++ (List.replicate m X).flatten) T.phaseRightOfC).1.flatten := by
    have hend : T.endR X (T.walkRight (centralBlocks tape).tail T.phaseRightOfC).2 % 30 =
        (T.walkRight (centralBlocks tape).tail T.phaseRightOfC).2 % 30 := hRend
    rw [T.walkRight_append, T.compile_centre apps tape r hr, hrright]
    show _ = T.rowC ++ ((T.walkRight (centralBlocks tape).tail T.phaseRightOfC).1 ++
      (T.walkRight (List.replicate m X).flatten (T.endR (centralBlocks tape).tail T.phaseRightOfC)).1).flatten
    rw [← T.walkRight_snd, List.flatten_append, blockDesign.walkRight_repeat hT X hXc _ hend m,
      List.append_assoc]
  obtain ⟨N, hN⟩ := blockDesign.centre_is_chain hS hC hT _ hall
  rw [← hright'] at hN
  have hlenN : (r.centre ++ (List.replicate m r.right).flatten).length = N := by rw [hN, spatial_length]
  generalize hbs : (centralBlocks tape).tail ++ (List.replicate m X).flatten = bs at hN hall ⊢
  obtain ⟨R, hRh⟩ := blockDesign.chain_head hS bs hall
  have hchain : (blockDesign.chain (.C :: bs)).map (Part.advanceN 48) =
      blockStartSeam :: (R.map (blockMove .C)).map (Part.advanceN 48) := by
    have hd : (blockDesign.gliders .C).dropLast = [] := by rw [hC]; rfl
    rw [BlockDesign.chain, hd, List.nil_append, hRh]
    rfl
  have inv : LeftInv ((blockDesign.chain (.C :: bs)).map (Part.advanceN 48)) 0 (blockLeft .C 48) :=
    ⟨_, _, hchain, block_left_C.1, block_left_C.2⟩
  have hline : lineAt (blockDesign.chain (.C :: bs)) 48 =
      gliderLine 0 ((blockDesign.chain (.C :: bs)).map (Part.advanceN 48)) := by
    unfold lineAt
    exact gliderLine_ph _ _ _ (by rw [hchain]; exact List.cons_ne_nil _ _)
  have hYn : ∀ b ∈ (List.replicate n Y).flatten, b = .A ∨ b = .B := by
    intro b hb
    simp only [List.mem_flatten, List.mem_replicate] at hb
    obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
    exact hYab b hl
  have key := block_left_chain hT _ hYn 0 (by omega) _ _ inv N
  rw [← hline, ← hN, ← hleft] at key
  rw [List.append_assoc, List.length_append, hlenN]
  exact key

theorem upBetween_apart (a b : Part) (e : Int) (k : Nat) (u : Int)
    (h : upBetween 0 a.toPlaced b.toPlaced = some u) :
    upBetween 0 (a.shift (e - 28 * (k : Int))).toPlaced (b.shift e).toPlaced = some (u + 6 * (k : Int)) := by
  unfold upBetween PlacedGlider.upKey at h ⊢
  simp only [Part.toPlaced, Part.shift] at h ⊢
  cases hs : sideRows a.kind with
  | none => simp [hs] at h
  | some oa =>
    cases ht : sideRows b.kind with
    | none => simp [hs, ht] at h
    | some ob =>
      simp only [hs, ht, Option.map_some, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, Bool.false_eq_true,
        Option.pure_def] at h ⊢
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        rw [ite_eq_left (by omega), Option.some.injEq]
        omega
      · simp at h

def blockA4Near (q : Nat) : Part := ((blockA4 1 17).advanceN q).shift (-blockRight .B q)

def blockA4Far (q : Nat) : Part :=
  ((blockA4 1 17).advanceN ((q + 1) % 3)).shift (-(blockRight .B q - blockLeft .B q) - blockRight .B ((q + 1) % 3))

theorem block_up_base : ∀ q, q < 3 → upBetween 0 (blockA4Far q).toPlaced (blockA4Near q).toPlaced = some 5 := by
  decide +kernel

theorem block_ossifier_up (q : Nat) (hq : q < 3) (e : Int) (k : Nat) :
    upBetween 0
        (((blockA4 1 17).advanceN ((q + 1) % 3)).shift
          (e - (blockRight .B q - blockLeft .B q) - 28 * (k : Int) - blockRight .B ((q + 1) % 3))).toPlaced
        (((blockA4 1 17).advanceN q).shift (e - blockRight .B q)).toPlaced =
      some (5 + 6 * (k : Int)) := by
  have h := upBetween_apart _ _ e k _ (block_up_base q hq)
  unfold blockA4Far blockA4Near at h
  rw [Part.shift_shift, Part.shift_shift] at h
  rw [show e - (blockRight .B q - blockLeft .B q) - 28 * (k : Int) - blockRight .B ((q + 1) % 3) =
      -(blockRight .B q - blockLeft .B q) - blockRight .B ((q + 1) % 3) + (e - 28 * (k : Int)) by omega,
    show e - blockRight .B q = -blockRight .B q + e by omega]
  exact h

theorem block_leftParts_A (q : Nat) (hq : q < 3) (bs : List Block) :
    ∀ (k : Nat) (e : Int) (gs : List Part),
      blockDesign.leftParts (List.replicate k .A ++ bs) q e gs = blockDesign.leftParts bs q (e - 28 * (k : Int)) gs
  | 0, e, gs => by simp
  | k + 1, e, gs => by
    have hw : blockRight .A q - blockLeft .A q = 28 := by simp only [blockRight, blockLeft]; omega
    have h0 : blockDesign.leftOffset .A = 0 := rfl
    have hg : blockDesign.gliders .A = [] := rfl
    rw [List.replicate_succ, List.cons_append, BlockDesign.leftParts, h0, hg, hw, Nat.add_zero,
      Nat.mod_eq_of_lt hq, List.map_nil, List.nil_append, block_leftParts_A q hq bs k]
    congr 1
    omega

theorem block_leftParts_pair (q : Nat) (_hq : q < 3) (e : Int) (k : Nat) (bs : List Block) (gs : List Part) :
    blockDesign.leftParts (.B :: (List.replicate k .A ++ .B :: bs)) q e gs =
      blockDesign.leftParts bs (((q + 1) % 3 + 1) % 3)
        (e - (blockRight .B q - blockLeft .B q) - 28 * (k : Int) -
          (blockRight .B ((q + 1) % 3) - blockLeft .B ((q + 1) % 3)))
        ((((blockA4 1 17).advanceN ((q + 1) % 3)).shift
            (e - (blockRight .B q - blockLeft .B q) - 28 * (k : Int) - blockRight .B ((q + 1) % 3))) ::
          (((blockA4 1 17).advanceN q).shift (e - blockRight .B q)) :: gs) := by
  have h1 : blockDesign.leftOffset .B = 1 := rfl
  have hg : blockDesign.gliders .B = [blockA4 1 17] := rfl
  rw [BlockDesign.leftParts, h1, hg, List.map_singleton, List.singleton_append,
    block_leftParts_A _ (Nat.mod_lt _ (by omega)), BlockDesign.leftParts, h1, hg, List.map_singleton,
    List.singleton_append]

theorem leftBlocks_reverse (v : Nat) :
    (leftBlocks v).reverse = .B :: (List.replicate 12 .A ++ .B :: (List.replicate 11 .A ++
      .B :: (List.replicate 13 .A ++ .B :: List.replicate v .A))) := by
  simp [leftBlocks]

theorem block_first_tape_up :
    upBetween 0 ((blockA4 1 17).shift (blockLeft .C 48 - blockRight .B 0)).toPlaced blockStartSeam.toPlaced = some 23 := by
  decide +kernel

end Rule110
