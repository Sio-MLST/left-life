import Rule110.Clusters.Placed
import Rule110.Run.Frame
import Rule110.Rule.LightCone
import Rule110.Rule.Translation

namespace Rule110

namespace StartAgree

def startParts (apps : List (List Sym)) (tape : List Sym) (rest : List Block) (N m : Nat) : List Part :=
  blockDesign.leftParts (List.replicate N (leftBlocks (leftV apps)).reverse).flatten 0 (blockLeft .C 48)
    ((blockDesign.chain (.C :: ((centralBlocks tape).tail ++ (List.replicate m rest).flatten))).map (Part.advanceN 48))

theorem rep_rep {α : Type} (s : List α) (j : Nat) : ∀ n,
    (List.replicate n (List.replicate j s).flatten).flatten = (List.replicate (n * j) s).flatten
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, rep_rep s j n, ← List.flatten_append,
      List.replicate_append_replicate]
    congr 2
    rw [Nat.succ_mul, Nat.add_comm]

theorem rep_split {α : Type} (s : List α) (a b : Nat) (h : a ≤ b) :
    (List.replicate b s).flatten = (List.replicate a s).flatten ++ (List.replicate (b - a) s).flatten := by
  rw [← List.flatten_append, List.replicate_append_replicate]
  congr 2
  omega

theorem rep_get {α : Type} (l : List α) : ∀ (n k : Nat), k < n * l.length →
    (List.replicate n l).flatten[k]? = l[k % l.length]?
  | 0, k, h => by simp at h
  | n + 1, k, h => by
    rw [List.replicate_succ, List.flatten_cons]
    by_cases c : k < l.length
    · rw [List.getElem?_append_left c, Nat.mod_eq_of_lt c]
    · rw [Nat.succ_mul] at h
      rw [List.getElem?_append_right (by omega), rep_get l n (k - l.length) (by omega),
        ← Nat.mod_eq_sub_mod (by omega)]

theorem rep_length {α : Type} (l : List α) (n : Nat) : (List.replicate n l).flatten.length = n * l.length := by
  simp [List.length_flatten, List.map_replicate, List.sum_replicate_nat]

theorem mod_back (q len j : Nat) (pos : 0 < len) (h : j < q * len) :
    (q * len - 1 - j) % len = len - 1 - j % len := by
  have d := Nat.div_add_mod j len
  have r := Nat.mod_lt j pos
  have lt : j / len < q := (Nat.div_lt_iff_lt_mul pos).mpr h
  have e : q * len - 1 - j = (len - 1 - j % len) + len * (q - j / len - 1) := by
    have a : len * (q - j / len - 1) + len * (j / len) + len = q * len := by
      rw [← Nat.mul_add, ← Nat.mul_succ, Nat.mul_comm q]
      congr 1
      omega
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem toRow_list (r : InitialRow) (n : Nat) (i : Int)
    (lo : -((List.replicate n r.left).flatten.length : Int) ≤ i)
    (hi : i < ((r.centre ++ (List.replicate n r.right).flatten).length : Int)) :
    ((List.replicate n r.left).flatten ++ (r.centre ++ (List.replicate n r.right).flatten))[
      (i + ((List.replicate n r.left).flatten.length : Int)).toNat]? = some (r.toRow i) := by
  have pl : 0 < r.left.length := List.length_pos_iff.mpr r.left_ne
  have pr : 0 < r.right.length := List.length_pos_iff.mpr r.right_ne
  rw [List.length_append] at hi
  rw [rep_length] at hi lo
  unfold InitialRow.toRow
  by_cases neg : i < 0
  · rw [ite_eq_left neg, List.getElem?_append_left (by rw [rep_length]; omega),
      rep_get _ _ _ (by rw [rep_length]; omega), rep_length]
    have e : (i + ((n * r.left.length : Nat) : Int)).toNat = n * r.left.length - 1 - (-1 - i).toNat := by omega
    rw [e, mod_back n r.left.length _ pl (by omega)]
    exact List.getElem?_eq_getElem _
  · rw [ite_eq_right neg, List.getElem?_append_right (by rw [rep_length]; omega), rep_length]
    have e : (i + ((n * r.left.length : Nat) : Int)).toNat - n * r.left.length = i.toNat := by omega
    rw [e]
    by_cases c : i.toNat < r.centre.length
    · rw [dite_eq_left c, List.getElem?_append_left c]
      exact List.getElem?_eq_getElem _
    · rw [dite_eq_right c, List.getElem?_append_right (by omega), rep_get _ _ _ (by omega)]
      exact List.getElem?_eq_getElem _

theorem spatial_get (x : Row) (a : Int) (n k : Nat) (h : k < n) : (spatial x a n)[k]? = some (x (a + k)) := by
  unfold spatial
  rw [List.getElem?_map, List.getElem?_range h]
  rfl

theorem line_rowOf (g : Part) (gs : List Part) :
    gliderLine 0 (g :: gs) = rowOf ((g :: gs).map Part.toPlaced) := by
  rw [gliderLine_eq_row]
  exact row_eq_rowOf _ _ _ (by omega)

theorem rows_agree (hS : blockDesign.SeamSpacing) (hC : blockDesign.gliders .C = [blockMove .C blockSeam])
    {T : BlockTable} (hT : blockDesign.table = some T) (apps : List (List Sym)) (tape : List Sym)
    (r : InitialRow) (hr : T.compile apps tape = some r) (rest : List Block) (hrest : rightBlocks apps = some rest)
    (n0 : Nat) : ∃ N0 m0, ∀ N m, N0 ≤ N → m0 ≤ m →
      AgreeOn r.toRow (shiftRow (rowOf ((startParts apps tape rest N m).map Part.toPlaced)) (-blockLeft .C 48))
        (-(n0 : Int)) n0 := by
  obtain ⟨right, rr, lr, hright, hrr, hlr, er, el⟩ := T.compile_sides apps tape r hr
  have same : rest = right := Option.some.inj (hrest.symm.trans hright)
  subst same
  have hrc := rightBlocks_chain _ rest hright
  have hcen := centralBlocks_tail_chain tape
  obtain ⟨-, hpR, hpL⟩ := blockDesign.rowC_of_table hT
  have hne : rest ≠ [] := by
    intro h; subst h; unfold rightBlocks at hright; split at hright <;> simp at hright
  generalize hseq : (leftBlocks (leftV apps)).reverse = seq at hlr
  have hseqAB : ∀ b ∈ seq, b = .A ∨ b = .B := by
    intro b hb
    rw [← hseq] at hb
    cases b <;> simp [leftBlocks, List.mem_replicate] at hb ⊢
  have hhead : seq.head? = some .B := by
    rw [← hseq]; simp [leftBlocks]
  have hPR : ∀ b0, rest.head? = some b0 → (T.data b0).period = 30 := by
    intro b0 h0
    obtain ⟨h1, h2, h3⟩ := hrc b0 (block_mem_head rest b0 h0)
    rw [blockDesign.data_of_table hT]
    cases b0 <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
  have hPL : (T.data .B).period = 3 := by rw [blockDesign.data_of_table hT]; rfl
  cases hhr : rest.head? with
  | none => simp [hne] at hhr
  | some b0 =>
  unfold BlockTable.periodic at hrr hlr
  simp only [hhr, hPR b0 hhr] at hrr
  simp only [hhead, hPL] at hlr
  obtain ⟨k, hk, hR, hRend⟩ := T.periodicAux_spec BlockTable.walkRight T.endR
    (fun a b p => T.walkRight_append a b p) (fun a p => T.walkRight_snd a p) (fun _ => rfl)
    (fun a b p => T.endR_append a b p) rest _ _ _ _ rr hrr
  obtain ⟨j, hj, hL, hLend⟩ := T.periodicAux_spec BlockTable.walkLeft T.endL
    (fun a b p => T.walkLeft_append a b p) (fun a p => by rw [T.walkLeft_eq]) (fun _ => rfl)
    (fun a b p => T.endL_append a b p) seq _ _ _ _ lr hlr
  rw [hpL] at hL hLend
  generalize hX : (List.replicate k rest).flatten = X at hR hRend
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
  refine ⟨n0 * j, n0 * k, fun N m hN hm => ?_⟩
  have hrleft : r.left = (T.walkLeft Y 0).1.reverse.flatten := by rw [el, hL]
  have hrright : r.right = (T.walkRight X (T.walkRight (centralBlocks tape).tail T.phaseRightOfC).2).1.flatten := by
    rw [er, hR]
  have hleft : (List.replicate n0 r.left).flatten =
      (T.walkLeft (List.replicate (n0 * j) seq).flatten 0).1.reverse.flatten := by
    rw [← rep_rep, hY, walkLeft_repeat hT Y hYab (by rw [hLend]) n0, hrleft]
  have hright' : r.centre ++ (List.replicate n0 r.right).flatten =
      T.rowC ++ (T.walkRight ((centralBlocks tape).tail ++ (List.replicate (n0 * k) rest).flatten)
        T.phaseRightOfC).1.flatten := by
    have hend : T.endR X (T.walkRight (centralBlocks tape).tail T.phaseRightOfC).2 % 30 =
        (T.walkRight (centralBlocks tape).tail T.phaseRightOfC).2 % 30 := hRend
    rw [← rep_rep, hX, T.walkRight_append, T.compile_centre apps tape r hr, hrright]
    show _ = T.rowC ++ ((T.walkRight (centralBlocks tape).tail T.phaseRightOfC).1 ++
      (T.walkRight (List.replicate n0 X).flatten (T.endR (centralBlocks tape).tail T.phaseRightOfC)).1).flatten
    rw [← T.walkRight_snd, List.flatten_append, blockDesign.walkRight_repeat hT X hXc _ hend n0,
      List.append_assoc]
  obtain ⟨Z, hZ⟩ : ∃ Z, (T.walkLeft (List.replicate N seq).flatten 0).1.reverse.flatten =
      Z ++ (List.replicate n0 r.left).flatten := by
    rw [rep_split seq (n0 * j) N hN, T.walkLeft_append, hleft]
    exact ⟨_, by rw [List.reverse_append, List.flatten_append]⟩
  obtain ⟨W, hW⟩ : ∃ W, T.rowC ++ (T.walkRight ((centralBlocks tape).tail ++ (List.replicate m rest).flatten)
      T.phaseRightOfC).1.flatten = (r.centre ++ (List.replicate n0 r.right).flatten) ++ W := by
    rw [rep_split rest (n0 * k) m hm, ← List.append_assoc (centralBlocks tape).tail, T.walkRight_append, hright']
    exact ⟨_, by rw [List.flatten_append, ← List.append_assoc]⟩
  have hall : ∀ b ∈ (centralBlocks tape).tail ++ (List.replicate m rest).flatten, BlockDesign.ChainBlock b := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hcen b hb
    · simp only [List.mem_flatten, List.mem_replicate] at hb
      obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
      exact hrc b hl
  obtain ⟨len, hlen⟩ := blockDesign.centre_is_chain hS hC hT _ hall
  have elen : (T.rowC ++ (T.walkRight ((centralBlocks tape).tail ++ (List.replicate m rest).flatten)
      T.phaseRightOfC).1.flatten).length = len := by rw [hlen, spatial_length]
  unfold startParts
  generalize hbs : (centralBlocks tape).tail ++ (List.replicate m rest).flatten = bs at hW hlen hall elen ⊢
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
  have hseqN : ∀ b ∈ (List.replicate N seq).flatten, b = .A ∨ b = .B := by
    intro b hb
    simp only [List.mem_flatten, List.mem_replicate] at hb
    obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
    exact hseqAB b hl
  have key := block_left_chain hT _ hseqN 0 (by omega) _ _ inv len
  rw [← hline, ← hlen, hW, hZ] at key
  rw [hseq]
  have ne : blockDesign.leftParts (List.replicate N seq).flatten 0 (blockLeft .C 48)
      ((blockDesign.chain (.C :: bs)).map (Part.advanceN 48)) ≠ [] := by
    rw [hchain]
    exact leftParts_ne_nil _ _ _ _ _ (List.cons_ne_nil _ _)
  generalize blockDesign.leftParts (List.replicate N seq).flatten 0 (blockLeft .C 48)
    ((blockDesign.chain (.C :: bs)).map (Part.advanceN 48)) = L at key ne ⊢
  cases L with
  | nil => exact absurd rfl ne
  | cons g gs =>
    rw [line_rowOf] at key
    intro i lo hi
    have la : n0 ≤ (List.replicate n0 r.left).flatten.length := by
      rw [rep_length]
      exact Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr r.left_ne)
    have lb : n0 ≤ (r.centre ++ (List.replicate n0 r.right).flatten).length := by
      rw [List.length_append, rep_length]
      have := Nat.le_mul_of_pos_right n0 (List.length_pos_iff.mpr r.right_ne)
      omega
    have A := toRow_list r n0 i (by omega) (by omega)
    have lW : len = (r.centre ++ (List.replicate n0 r.right).flatten).length + W.length := by
      rw [← elen, hW, List.length_append]
    have B := congrArg (fun l => l[Z.length + (i + ((List.replicate n0 r.left).flatten.length : Int)).toNat]?) key
    try dsimp only at B
    rw [spatial_get _ _ _ _ (by rw [List.length_append]; omega), List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← List.append_assoc,
      List.getElem?_append_left (by rw [List.length_append]; omega), A] at B
    have B' := Option.some.inj B
    unfold shiftRow
    rw [B']
    congr 1
    rw [List.length_append]
    omega

theorem evolve_agree (hS : blockDesign.SeamSpacing) (hC : blockDesign.gliders .C = [blockMove .C blockSeam])
    {T : BlockTable} (hT : blockDesign.table = some T) (apps : List (List Sym)) (tape : List Sym)
    (r : InitialRow) (hr : T.compile apps tape = some r) (rest : List Block) (hrest : rightBlocks apps = some rest)
    (t : Nat) (j : Int) : ∃ N0 m0, ∀ N m, N0 ≤ N → m0 ≤ m →
      spatial (evolve t r.toRow) j 14 =
        spatial (evolve t (rowOf ((startParts apps tape rest N m).map Part.toPlaced))) (j + blockLeft .C 48) 14 := by
  obtain ⟨N0, m0, h⟩ := rows_agree hS hC hT apps tape r hr rest hrest (j.natAbs + t + 20)
  refine ⟨N0, m0, fun N m hN hm => ?_⟩
  have a := evolve_agreeOn (h N m hN hm) t
  rw [evolve_shift] at a
  unfold spatial
  refine List.map_congr_left fun i hi => ?_
  have il := List.mem_range.mp hi
  have e := a (j + Int.ofNat i) (by simp only [Int.ofNat_eq_natCast]; omega) (by simp only [Int.ofNat_eq_natCast]; omega)
  rw [e]
  unfold shiftRow
  congr 1
  omega

end StartAgree

end Rule110
