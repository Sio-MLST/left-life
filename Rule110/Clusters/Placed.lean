import Rule110.Clusters.Carries
import Rule110.Ether.Free

namespace Rule110

def Good (a b : Part) : Prop := (a.right - b.left) % 14 = 0 ∧ a.hi ≤ b.lo

def Strung : List Part → Prop
  | a :: b :: rest => Good a b ∧ Strung (b :: rest)
  | _ => True

theorem strung_append (m : Part) (B : List Part) :
    ∀ A : List Part, Strung (A ++ [m]) → Strung (m :: B) → Strung (A ++ m :: B)
  | [], _, h2 => h2
  | [_], h1, h2 => ⟨h1.1, h2⟩
  | _ :: a' :: A, h1, h2 => ⟨h1.1, strung_append m B (a' :: A) h1.2 h2⟩

theorem strung_of_pairs : ∀ l : List Part, (∀ g ∈ l.zip l.tail, Good g.1 g.2) → Strung l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h =>
    ⟨h (a, b) List.mem_cons_self,
      strung_of_pairs (b :: rest) (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

theorem strung_of_fit (n : Nat) (l : List Part) (h : blockFitB l = true) (hk : ∀ g ∈ l, ClusterKind g.kind) :
    Strung (l.map (Part.advanceN n)) := by
  apply strung_of_pairs
  intro g hg
  refine ⟨block_pairs_advance n l h g hg, ?_⟩
  have e : (l.map (Part.advanceN n)).tail = l.tail.map (Part.advanceN n) := by cases l <;> rfl
  rw [e, List.zip_map] at hg
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hg
  have ha : ClusterKind a.kind := hk a (List.of_mem_zip hab).1
  have hb : ClusterKind b.kind := hk b (List.mem_of_mem_tail (List.of_mem_zip hab).2)
  unfold blockFitB at h
  rw [List.all_eq_true] at h
  have m := h (a, b) hab
  simp only [Bool.and_eq_true, beq_iff_eq] at m
  exact partsApart_forever a b ha.1 hb.1 (by rw [ha.2, hb.2]) m.2 n

theorem Good.shift {a b : Part} (h : Good a b) (x : Int) : Good (a.shift x) (b.shift x) := by
  have ar : (a.shift x).right = a.right - x := by
    show a.kind.gdef.pr + 4 * (a.t : Int) - (a.off + x) = a.kind.gdef.pr + 4 * (a.t : Int) - a.off - x
    omega
  have bl : (b.shift x).left = b.left - x := by
    show b.kind.gdef.pl + 4 * (b.t : Int) - (b.off + x) = b.kind.gdef.pl + 4 * (b.t : Int) - b.off - x
    omega
  have ahi : (a.shift x).hi = a.hi + x := by
    show a.entry.1 + (a.off + x) + (a.entry.2.2 : Int) = a.entry.1 + a.off + (a.entry.2.2 : Int) + x
    omega
  have blo : (b.shift x).lo = b.lo + x := by
    show b.entry.1 + (b.off + x) = b.entry.1 + b.off + x
    omega
  have h1 := h.1
  have h2 := h.2
  refine ⟨?_, ?_⟩
  · rw [ar, bl]; omega
  · rw [ahi, blo]; omega

theorem strung_shift (x : Int) : ∀ l : List Part, Strung l → Strung (l.map (Part.shift x))
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: rest, h => ⟨h.1.shift x, strung_shift x (b :: rest) h.2⟩

theorem map_blockMove_advanceN (b : Block) (l : List Part) (n : Nat) :
    (l.map (blockMove b)).map (Part.advanceN n) =
      (l.map (Part.advanceN (blockOffset b + n))).map (Part.shift (blockShift b)) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro q _
  show ((q.advanceN (blockOffset b)).shift (blockShift b)).advanceN n =
    (q.advanceN (blockOffset b + n)).shift (blockShift b)
  rw [Part.advanceN_shift, Part.advanceN_add]

theorem strung_chain (hS : blockDesign.SeamSpacing) :
    ∀ (bs : List Block), (∀ b ∈ bs, BlockDesign.ChainBlock b) → ∀ n : Nat,
      Strung ((blockDesign.chain bs).map (Part.advanceN n))
  | [], _, _ => trivial
  | b :: bs, hbs, n => by
    have hf := hS b (hbs b List.mem_cons_self)
    have hbs' : ∀ x ∈ bs, BlockDesign.ChainBlock x := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    obtain ⟨es, -⟩ := blockDesign.gliders_split b hf
    obtain ⟨R, hR⟩ := blockDesign.chain_head hS bs hbs'
    have emap := map_blockMove_advanceN b (blockDesign.chain bs) n
    have e2 : (blockDesign.chain bs).map (blockMove b) = blockMove b blockSeam :: R.map (blockMove b) := by
      rw [hR, List.map_cons]
    have left := strung_of_fit n _ hf.fit hf.kinds
    rw [es, List.map_append, List.map_singleton] at left
    have right := strung_shift (blockShift b) _ (strung_chain hS bs hbs' (blockOffset b + n))
    rw [← emap, e2, List.map_cons] at right
    rw [BlockDesign.chain, List.map_append, e2, List.map_cons]
    exact strung_append _ _ _ left right

theorem strung_left :
    ∀ (bs : List Block), (∀ b ∈ bs, b = .A ∨ b = .B) → ∀ (q : Nat), q < 3 → ∀ (e : Int) (gs : List Part),
      LeftInv gs q e → Strung gs → Strung (blockDesign.leftParts bs q e gs)
  | [], _, _, _, _, _, _, hs => hs
  | b :: bs, hbs, q, hq, e, gs, h, hs => by
    have hb := hbs b List.mem_cons_self
    have inv := (block_left_step b hb q hq e gs h 0).2
    rw [BlockDesign.leftParts]
    refine strung_left bs (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) _ (Nat.mod_lt _ (by omega)) _ _ inv ?_
    rcases hb with rfl | rfl
    · have hg : blockDesign.gliders .A = [] := rfl
      rw [hg, List.map_nil, List.nil_append]
      exact hs
    · have hg : blockDesign.gliders .B = [blockA4 1 17] := rfl
      obtain ⟨g, rest, rfl, hlo, hph⟩ := h
      have facts := block_left_B q hq
      simp only [blockLeftB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at facts
      obtain ⟨⟨⟨-, f2⟩, f3⟩, -⟩ := facts
      rw [hg, List.map_singleton, List.singleton_append]
      generalize (blockA4 1 17).advanceN q = a at f2 f3 ⊢
      have ahi : (a.shift (e - blockRight .B q)).hi = a.hi + (e - blockRight .B q) := by
        show a.entry.1 + (a.off + (e - blockRight .B q)) + (a.entry.2.2 : Int) =
          a.entry.1 + a.off + (a.entry.2.2 : Int) + (e - blockRight .B q)
        omega
      have ar : (a.shift (e - blockRight .B q)).right = a.right - (e - blockRight .B q) := by
        show a.kind.gdef.pr + 4 * (a.t : Int) - (a.off + (e - blockRight .B q)) =
          a.kind.gdef.pr + 4 * (a.t : Int) - a.off - (e - blockRight .B q)
        omega
      refine ⟨⟨?_, ?_⟩, hs⟩
      · rw [ar]; omega
      · rw [ahi]; omega

theorem leftParts_ne_nil (D : BlockDesign) :
    ∀ (bs : List Block) (q : Nat) (e : Int) (gs : List Part), gs ≠ [] → D.leftParts bs q e gs ≠ []
  | [], _, _, _, h => h
  | _ :: bs, _, _, _, h => leftParts_ne_nil D bs _ _ _ (List.append_ne_nil_of_right_ne_nil _ h)

theorem strung_joined : ∀ l : List Part, Strung l → Free.Joined (l.map Part.toPlaced)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: rest, h => ⟨h.1.1, strung_joined (b :: rest) h.2⟩

theorem strung_apart : ∀ l : List Part, Strung l → Free.Apart 0 (l.map Part.toPlaced)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    refine ⟨?_, strung_apart (b :: rest) h.2⟩
    have h2 : a.entry.1 + a.off + (a.entry.2.2 : Int) ≤ b.entry.1 + b.off := h.1.2
    show a.off + a.entry.1 + (a.entry.2.2 : Int) + 0 ≤ b.off + b.entry.1
    omega

theorem gliderLine_eq_row (ph : Int) (g : Part) (gs : List Part) :
    gliderLine ph (g :: gs) = Crossing.row g.toPlaced.leftPhase ((g :: gs).map Part.toPlaced) := by
  have e : ∀ l : List Part, partPieces l = (l.map Part.toPlaced).map Crossing.piece := by
    intro l
    rw [List.map_map]
    unfold partPieces
    apply List.map_congr_left
    intro q _
    show (q.entry.1 + q.off, q.entry.2.1, q.entry.2.2, q.right) =
      (q.off + q.entry.1, q.entry.2.1, q.entry.2.2, q.right)
    rw [Int.add_comm]
  show placeRow g.left (partPieces (g :: gs)) = placeRow g.left (((g :: gs).map Part.toPlaced).map Crossing.piece)
  rw [e]

def blockRowParts (tape : List Sym) (X Y : List Block) (n m : Nat) : List Part :=
  blockDesign.leftParts (List.replicate n Y).flatten 0 (blockLeft .C 48)
    ((blockDesign.chain (.C :: ((centralBlocks tape).tail ++ (List.replicate m X).flatten))).map (Part.advanceN 48))

def CarriesGliders (apps : List (List Sym)) (tape : List Sym) (r : InitialRow) : Prop :=
  ∃ (right X Y : List Block), rightBlocks apps = some right ∧
    (∃ k, 0 < k ∧ X = (List.replicate k right).flatten) ∧
    (∃ k, 0 < k ∧ Y = (List.replicate k (leftBlocks (leftV apps)).reverse).flatten) ∧
    ∀ n m : Nat, ∃ (g : PlacedGlider) (rest : List PlacedGlider),
      (blockRowParts tape X Y n m).map Part.toPlaced = g :: rest ∧
      Free.Joined (g :: rest) ∧ Free.Apart 0 (g :: rest) ∧
      (List.replicate n r.left).flatten ++ r.centre ++ (List.replicate m r.right).flatten =
        spatial (Crossing.row g.leftPhase (g :: rest))
          (blockLeft .C 48 - ((List.replicate n r.left).flatten.length : Int))
          ((List.replicate n r.left).flatten ++ r.centre ++ (List.replicate m r.right).flatten).length

theorem carries_gliders (hS : blockDesign.SeamSpacing) (hC : blockDesign.gliders .C = [blockMove .C blockSeam])
    {T : BlockTable} (hT : blockDesign.table = some T) (apps : List (List Sym)) (tape : List Sym)
    (r : InitialRow) (hr : T.compile apps tape = some r) : CarriesGliders apps tape r := by
  obtain ⟨right, X, Y, hright, hX, hY, cells⟩ := carries_clusters hS hC hT apps tape r hr
  refine ⟨right, X, Y, hright, hX, hY, fun n m => ?_⟩
  have hXc : ∀ b ∈ X, BlockDesign.ChainBlock b := by
    obtain ⟨k, -, rfl⟩ := hX
    intro b hb
    simp only [List.mem_flatten, List.mem_replicate] at hb
    obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
    exact rightBlocks_chain _ _ hright b hl
  have hYab : ∀ b ∈ (List.replicate n Y).flatten, b = .A ∨ b = .B := by
    obtain ⟨k, -, rfl⟩ := hY
    intro b hb
    simp only [List.mem_flatten, List.mem_replicate] at hb
    obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
    simp only [List.mem_flatten, List.mem_replicate] at hl
    obtain ⟨l', ⟨-, rfl⟩, hl'⟩ := hl
    rw [List.mem_reverse] at hl'
    unfold leftBlocks at hl'
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hl'
    rcases hl' with ((((((h | h) | h) | h) | h) | h) | h) | h
    all_goals first
      | exact Or.inl h.2
      | exact Or.inr h.2
      | exact Or.inr h
  have hall : ∀ b ∈ (centralBlocks tape).tail ++ (List.replicate m X).flatten, BlockDesign.ChainBlock b := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact centralBlocks_tail_chain tape b hb
    · simp only [List.mem_flatten, List.mem_replicate] at hb
      obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
      exact hXc b hl
  have key := cells n m
  change _ = spatial (gliderLine 0 (blockRowParts tape X Y n m)) _ _ at key
  have hstart : ∃ R, (blockDesign.chain (.C :: ((centralBlocks tape).tail ++ (List.replicate m X).flatten))).map
        (Part.advanceN 48) = blockStartSeam :: R ∧ Strung (blockStartSeam :: R) := by
    generalize (centralBlocks tape).tail ++ (List.replicate m X).flatten = bs at hall ⊢
    obtain ⟨R, hR⟩ := blockDesign.chain_head hS bs hall
    have hd : (blockDesign.gliders .C).dropLast = [] := by rw [hC]; rfl
    have hchain : (blockDesign.chain (.C :: bs)).map (Part.advanceN 48) =
        blockStartSeam :: (R.map (blockMove .C)).map (Part.advanceN 48) := by
      rw [BlockDesign.chain, hd, List.nil_append, hR]
      rfl
    refine ⟨_, hchain, ?_⟩
    rw [← hchain, BlockDesign.chain, hd, List.nil_append, map_blockMove_advanceN]
    exact strung_shift _ _ (strung_chain hS bs hall _)
  obtain ⟨R, hchain, hs⟩ := hstart
  have inv : LeftInv (blockStartSeam :: R) 0 (blockLeft .C 48) := ⟨_, _, rfl, block_left_C.1, block_left_C.2⟩
  have strung : Strung (blockRowParts tape X Y n m) := by
    unfold blockRowParts
    rw [hchain]
    exact strung_left _ hYab 0 (by omega) _ _ inv hs
  have ne : blockRowParts tape X Y n m ≠ [] := by
    unfold blockRowParts
    rw [hchain]
    exact leftParts_ne_nil _ _ _ _ _ (List.cons_ne_nil _ _)
  generalize blockRowParts tape X Y n m = L at key strung ne ⊢
  cases L with
  | nil => exact absurd rfl ne
  | cons g rest =>
    rw [gliderLine_eq_row] at key
    exact ⟨g.toPlaced, rest.map Part.toPlaced, rfl, strung_joined _ strung, strung_apart _ strung, key⟩

end Rule110
