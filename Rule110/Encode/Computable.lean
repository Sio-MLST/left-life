import Rule110.Encode.Finite
import Rule110.Encode.PrimRec
import Rule110.Machine.Embed
import Rule110.Machine.TmToTag

namespace Rule110

theorem Data.ofList_injective : ∀ {as bs : List Data}, Data.ofList as = Data.ofList bs → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Data.ofList, Data.cons.injEq] at h
    rw [h.1, Data.ofList_injective h.2]

theorem Data.ofBits_injective {as bs : List Bool} (h : Data.ofBits as = Data.ofBits bs) : as = bs :=
  (List.map_inj_right (fun x y hxy => by cases x <;> cases y <;> simp_all [Data.ofBool])).mp
    (Data.ofList_injective h)

theorem Data.ofRow_injective {r s : InitialRow} (h : Data.ofRow r = Data.ofRow s) : r = s := by
  have h := Data.ofList_injective h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨hl, hc, hr⟩ := h
  cases r; cases s
  simp only [InitialRow.mk.injEq]
  exact ⟨Data.ofBits_injective hl, Data.ofBits_injective hc, Data.ofBits_injective hr⟩

def Block.code : Block → Fin 13
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5 | .G => 6
  | .H => 7 | .I => 8 | .J => 9 | .K => 10 | .L => 11

def Block.ofCode : Fin 13 → Block
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | 5 => .F | 6 => .G
  | 7 => .H | 8 => .I | 9 => .J | 10 => .K | _ => .L

theorem Block.ofCode_code (b : Block) : Block.ofCode b.code = b := by cases b <;> rfl

def Block.data (b : Block) : Data := Data.ofNat b.code.val

theorem movingDataBlocks_append : ∀ x y : List Sym,
    movingDataBlocks (x ++ y) = movingDataBlocks x ++ movingDataBlocks y
  | [], _ => rfl
  | .N :: t, y => by simp only [List.cons_append, movingDataBlocks, movingDataBlocks_append t y]
  | .Y :: t, y => by simp only [List.cons_append, movingDataBlocks, movingDataBlocks_append t y]

theorem movingDataBlocks_replicate (w : List Sym) : ∀ n : Nat,
    movingDataBlocks (List.replicate n w).flatten = (List.replicate n (movingDataBlocks w)).flatten
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, movingDataBlocks_append, movingDataBlocks_replicate w n,
      List.replicate_succ, List.flatten_cons]

def symbolBlocks {m s : Nat} (ord : List (Phi m s)) (φ : Phi m s) : List Block :=
  movingDataBlocks (encodeSymbol (paddedSize ord.length) (ord.idxOf φ + 1))

theorem movingDataBlocks_encodeTape_replicate {m s : Nat} (ord : List (Phi m s)) (n : Nat) (φ : Phi m s) :
    movingDataBlocks (encodeTape ord (List.replicate n φ)) = (List.replicate n (symbolBlocks ord φ)).flatten := by
  unfold symbolBlocks
  rw [← movingDataBlocks_replicate]
  congr 1
  unfold encodeTape
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatMap_cons, ih, List.replicate_succ, List.flatten_cons]

theorem movingDataBlocks_encodeTape_append {m s : Nat} (ord : List (Phi m s)) (x y : List (Phi m s)) :
    movingDataBlocks (encodeTape ord (x ++ y)) =
      movingDataBlocks (encodeTape ord x) ++ movingDataBlocks (encodeTape ord y) := by
  unfold encodeTape
  rw [List.flatMap_append, movingDataBlocks_append]

theorem centralBlocks_tail (tape : List Sym) :
    (centralBlocks tape).tail =
      (movingDataBlocks tape).dropLast ++ (if (movingDataBlocks tape).isEmpty then [] else [.G]) := rfl

theorem weightedSum_unary (s : Nat) : ∀ {n : Nat} (d : List (Fin n)) (f : Data → Data → Data),
    (∀ (a : Fin n) (r : Data), f (Data.ofNat a.val) r =
      Data.rep (Data.ofNat s) (Data.append r (Data.ofNat (s - idx a)))) →
    Data.recurse (fun _ => .nil) (fun z => f z.tail.head z.tail.tail.tail) .nil (Data.ofWord d) =
      Data.ofNat (weightedSum s (d.map idx) 1)
  | _, [], _, _ => rfl
  | _, a :: d, f, hf => by
    have ih := weightedSum_unary s d f hf
    show f (Data.ofNat a.val)
      (Data.recurse (fun _ => .nil) (fun z => f z.tail.head z.tail.tail.tail) .nil (Data.ofWord d)) = _
    rw [ih, hf, Data.ofNat_eq_replicate (weightedSum s (d.map idx) 1), Data.ofNat_eq_replicate (s - idx a),
      Data.append_ofList, List.replicate_append_replicate, Data.ofNat_eq_replicate s, ← Data.ofNat_eq_replicate
        (weightedSum s (d.map idx) 1 + (s - idx a)), Data.rep_ofList, List.flatten_replicate_replicate,
      ← Data.ofNat_eq_replicate, List.map_cons, weightedSum_cons, Nat.pow_one, Nat.mul_comm _ s, Nat.mul_add,
      Nat.mul_comm (s - idx a) s, Nat.add_comm]

def walkNext (T : BlockTable) {N : Nat} (hN : 0 < N) (a : Fin 13) (r : Fin N) : Fin N :=
  ⟨(T.data (Block.ofCode a)).phaseRight r.val % N, Nat.mod_lt _ hN⟩

def walkOut (T : BlockTable) {N : Nat} (a : Fin 13) (r : Fin N) : List Data :=
  ((T.data (Block.ofCode a)).row r.val).map Data.ofBool

theorem transduce_walkRight (T : BlockTable) {N : Nat} (hT : T.FiniteState N) :
    ∀ (bs : List Block) (p : Nat) (r : Fin N), r.val = p % N →
      (transduce (walkOut T) (walkNext T hT.1) (bs.map Block.code) r).1 =
          ((T.walkRight bs p).1.flatten).map Data.ofBool ∧
        (transduce (walkOut T) (walkNext T hT.1) (bs.map Block.code) r).2.val = (T.walkRight bs p).2 % N
  | [], _, _, hr => ⟨rfl, hr⟩
  | b :: bs, p, r, hr => by
    have h := hT.agree_self
    have hp : r.val % N = p % N := by rw [hr, Nat.mod_mod]
    have next : (walkNext T hT.1 b.code r).val = (T.data b).phaseRight p % N := by
      simp only [walkNext, Block.ofCode_code]
      exact h.right b _ _ hp
    have ih := transduce_walkRight T hT bs ((T.data b).phaseRight p) _ next
    have row : (T.data b).row r.val = (T.data b).row p := h.row b _ _ hp
    simp only [List.map_cons, transduce, BlockTable.walkRight]
    refine ⟨?_, ih.2⟩
    rw [ih.1]
    simp only [walkOut, Block.ofCode_code, row, List.flatten_cons, List.map_append]

theorem compile_primitive_recursive (T : BlockTable) (N : Nat) (hT : T.FiniteState N) (M : TuringMachine)
    (_total : ∀ input, (compile T M.toTM (M.toConfig input)).isSome = true) :
    ∃ encode : Data → Data, PrimitiveRecursive encode ∧
      ∀ input r, compile T M.toTM (M.toConfig input) = some r → encode (Data.ofWord input) = Data.ofRow r := by
  let s := M.toTM.t + 2
  let ord := tagOrder M.toTM.m s
  let apps := (cyclicOfTM M.toTM (M.toConfig [])).appendants
  have happs : ∀ input, (cyclicOfTM M.toTM (M.toConfig input)).appendants = apps := fun _ => rfl
  let γ : Fin M.toTM.m := (0 : M.State)
  let blocksH := symbolBlocks ord (Phi.H γ)
  let blocksL := symbolBlocks ord (Phi.L γ)
  let blocksR := symbolBlocks ord (Phi.R γ)
  obtain ⟨first, hfirst, efirst⟩ := PrimitiveRecursive.table (M.lastSymbol + 1) (fun c =>
    Data.ofList ((List.replicate (1 + s - idx c) blocksH).flatten.map Block.data))
  obtain ⟨term, hterm, eterm⟩ := PrimitiveRecursive.cases (M.lastSymbol + 1)
    (fun a r => Data.rep (Data.ofNat s) (Data.append r (Data.ofNat (s - idx a))))
    (fun a => .rep (.const _) (.append .id (.const _)))
  let weight : Data → Data := fun d =>
    Data.recurse (fun _ => .nil) (fun z => term (.cons z.tail.head z.tail.tail.tail)) .nil d
  have hweight : PrimitiveRecursive weight :=
    PrimitiveRecursive.rec2 .nil
      (.comp hterm (.cons (.comp .head .tail) (.comp .tail (.comp .tail .tail)))) .nil .id
  have eweight : ∀ d : List M.Symbol, weight (Data.ofWord d) = Data.ofNat (weightedSum s (d.map idx) 1) :=
    fun d => weightedSum_unary s d (fun a r => term (.cons a r)) (fun a r => eterm a r)
  let body : Data → Data := fun w =>
    Data.append (first w.head)
      (Data.append (Data.ofList ((List.replicate s blocksL).flatten.map Block.data))
        (Data.rep (Data.ofList (blocksR.map Block.data)) (weight w.tail)))
  have hbody : PrimitiveRecursive body :=
    .append (.comp hfirst .head)
      (.append (.const _) (.rep (.const _) (.comp hweight .tail)))
  have ebody : ∀ input : List M.Symbol, body (Data.ofWord input) =
      Data.ofList ((movingDataBlocks (cyclicTapeOfTM M.toTM (M.toConfig input))).map Block.data) := by
    intro input
    have hc : (Data.ofWord input).head = Data.ofNat (input.getD 0 (0 : M.Symbol)).val := by
      cases input <;> rfl
    have hd : (Data.ofWord input).tail = Data.ofWord (input.drop 1) := by cases input <;> rfl
    have htape : movingDataBlocks (cyclicTapeOfTM M.toTM (M.toConfig input)) =
        (List.replicate (1 + s - idx (input.getD 0 (0 : M.Symbol))) blocksH).flatten ++
          ((List.replicate s blocksL).flatten ++
            (List.replicate (weightedSum s ((input.drop 1).map idx) 1) blocksR).flatten) := by
      have hL : s ^ ((M.toConfig input).b.length + 1) + weightedSum s (M.toConfig input).bIdx 1 = s := by
        show s ^ 1 + 0 = s
        rw [Nat.pow_one, Nat.add_zero]
      have e : tagTape M.toTM (M.toConfig input) =
          List.replicate (1 + s - idx (input.getD 0 (0 : M.Symbol))) (Phi.H γ) ++ List.replicate s (Phi.L γ) ++
            List.replicate (weightedSum s ((input.drop 1).map idx) 1) (Phi.R γ) := by
        refine Eq.trans ?_ (congrArg (fun k => List.replicate (1 + s - idx (input.getD 0 (0 : M.Symbol))) (Phi.H γ) ++
          List.replicate k (Phi.L γ) ++ List.replicate (weightedSum s ((input.drop 1).map idx) 1) (Phi.R γ)) hL)
        rfl
      unfold cyclicTapeOfTM
      rw [e, movingDataBlocks_encodeTape_append, movingDataBlocks_encodeTape_append,
        movingDataBlocks_encodeTape_replicate, movingDataBlocks_encodeTape_replicate,
        movingDataBlocks_encodeTape_replicate, List.append_assoc]
    show Data.append (first (Data.ofWord input).head) (Data.append _ (Data.rep _ (weight (Data.ofWord input).tail))) = _
    rw [hc, hd, efirst, eweight, Data.rep_ofList, Data.append_ofList, Data.append_ofList, htape]
    simp only [List.map_append, List.map_flatten, List.map_replicate]
  let central : Data → Data := fun w => Data.replaceLast (Block.data .G) (body w)
  have hcentral : PrimitiveRecursive central := .replaceLast (.const _) hbody
  have ecentral : ∀ input : List M.Symbol, central (Data.ofWord input) =
      Data.ofList (((centralBlocks (cyclicTapeOfTM M.toTM (M.toConfig input))).tail.map Block.code).map
        fun a => Data.ofNat a.val) := by
    intro input
    show Data.replaceLast (Block.data .G) (body (Data.ofWord input)) = _
    rw [ebody, Data.replaceLast_ofList, centralBlocks_tail, List.map_map]
    congr 1
    show _ = List.map Block.data _
    rw [List.map_append, List.map_dropLast, List.isEmpty_map]
    split <;> rfl
  obtain ⟨walk, hwalk, ewalk⟩ := PrimitiveRecursive.walk (walkOut T (N := N)) (walkNext T hT.1)
  let r0 : Fin N := ⟨T.phaseRightOfC % N, Nat.mod_lt _ hT.1⟩
  let entry : Data → Data := fun w => Data.nth r0.val (walk (central w))
  have hentry : PrimitiveRecursive entry := .nth _ (.comp hwalk hcentral)
  cases hright : rightBlocks apps with
  | none =>
    refine ⟨fun w => w, .id, fun input r h => ?_⟩
    unfold compile BlockTable.compile at h
    rw [happs, hright] at h
    exact nomatch h
  | some right =>
    let leftSeq := (leftBlocks (leftV apps)).reverse
    let leftBits : List Bool := match T.periodic BlockTable.walkLeft leftSeq T.phaseLeftOfC with
      | some rows => rows.reverse.flatMap (fun r => r)
      | none => []
    obtain ⟨rightOf, hrightOf, erightOf⟩ := PrimitiveRecursive.table N (fun p =>
      match T.periodic BlockTable.walkRight right p.val with
      | some rows => Data.ofBits rows.flatten
      | none => .nil)
    let encode : Data → Data := fun w =>
      .cons (Data.ofBits leftBits)
        (.cons (Data.append (Data.ofBits T.rowC) (entry w).head) (.cons (rightOf (entry w).tail) .nil))
    refine ⟨encode, .cons (.const _) (.cons (.append (.const _) (.comp .head hentry))
      (.cons (.comp hrightOf (.comp .tail hentry)) .nil)), fun input r h => ?_⟩
    have w := transduce_walkRight T hT (centralBlocks (cyclicTapeOfTM M.toTM (M.toConfig input))).tail
      T.phaseRightOfC r0 rfl
    have ee : entry (Data.ofWord input) =
        .cons (Data.ofList (transduce (walkOut T) (walkNext T hT.1)
            ((centralBlocks (cyclicTapeOfTM M.toTM (M.toConfig input))).tail.map Block.code) r0).1)
          (Data.ofNat (transduce (walkOut T) (walkNext T hT.1)
            ((centralBlocks (cyclicTapeOfTM M.toTM (M.toConfig input))).tail.map Block.code) r0).2.val) := by
      show Data.nth r0.val (walk (central (Data.ofWord input))) = _
      rw [ecentral, ewalk]
      exact Data.nth_states _ r0
    unfold compile BlockTable.compile at h
    rw [happs, hright] at h
    simp only at h
    generalize hq : T.walkRight (centralBlocks (cyclicTapeOfTM M.toTM (M.toConfig input))).tail
      T.phaseRightOfC = q at h w
    obtain ⟨centreRows, pCentre⟩ := q
    simp only at h w
    have hper : T.periodic BlockTable.walkRight right pCentre =
        T.periodic BlockTable.walkRight right (pCentre % N) :=
      periodic_congr hT.agree_self BlockTable.walkRight right
        (fun p q hpq => walkRight_congr hT.agree_self right p q hpq) (Nat.mod_mod _ _).symm
    split at h
    · rename_i rightRows leftRows hR hL
      split at h
      · cases h
      split at h
      · cases h
      simp only [Option.some.injEq] at h
      subst h
      have eL : leftBits = leftRows.reverse.flatMap (fun r => r) := by
        have hL' : T.periodic BlockTable.walkLeft leftSeq T.phaseLeftOfC = some leftRows := hL
        simp only [leftBits, hL']
      have eR : rightOf (entry (Data.ofWord input)).tail = Data.ofBits rightRows.flatten := by
        have e := erightOf ⟨pCentre % N, Nat.mod_lt _ hT.1⟩
        have hR' : T.periodic BlockTable.walkRight right (pCentre % N) = some rightRows := hper ▸ hR
        rw [hR'] at e
        simp only [ee, Data.tail, w.2]
        exact e
      have eC : Data.append (Data.ofBits T.rowC) (entry (Data.ofWord input)).head =
          Data.ofBits (T.rowC ++ centreRows.flatten) := by
        simp only [ee, Data.head, w.1, Data.ofBits, Data.append_ofList, List.map_append]
      simp only [encode, eL, eR, eC, Data.ofRow, Data.ofList]
    · cases h

end Rule110
