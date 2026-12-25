import Rule110.Machine.Lengths

namespace Rule110

namespace CyclicTagSystem

def app (C : CyclicTagSystem) (i : Nat) : List Sym := C.appendants.getD i []

def out (C : CyclicTagSystem) : Nat → List Sym → List Sym
  | _, [] => []
  | i, .Y :: w => C.app i ++ out C ((i + 1) % C.appendants.length) w
  | i, .N :: w => out C ((i + 1) % C.appendants.length) w

theorem run_add (C : CyclicTagSystem) (a b : Nat) (st : Nat × List Sym) :
    C.run (a + b) st = (C.run a st).bind (C.run b) := by
  induction a generalizing st with
  | zero => simp [run]
  | succ a ih =>
    obtain ⟨i, t⟩ := st
    rw [Nat.succ_add]
    simp only [run]
    cases C.step i t with
    | none => rfl
    | some st' => exact ih st'

theorem run_none_le (C : CyclicTagSystem) {a b : Nat} {st : Nat × List Sym} (hab : a ≤ b)
    (h : C.run a st = none) : C.run b st = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [run_add, h]; rfl

theorem run_word (C : CyclicTagSystem) (hL : 0 < C.appendants.length) :
    ∀ (w r : List Sym) (i : Nat), i < C.appendants.length →
      C.run w.length (i, w ++ r) = some ((i + w.length) % C.appendants.length, r ++ C.out i w)
  | [], r, i, hi => by simp [run, out, Nat.mod_eq_of_lt hi]
  | σ :: w, r, i, hi => by
    have hi' : (i + 1) % C.appendants.length < C.appendants.length := Nat.mod_lt _ hL
    have hidx : ((i + 1) % C.appendants.length + w.length) % C.appendants.length
        = (i + (w.length + 1)) % C.appendants.length := by
      rw [Nat.mod_add_mod]; congr 1; omega
    cases σ with
    | Y =>
      have ih := run_word C hL w (r ++ C.app i) _ hi'
      simp only [List.length_cons, run, List.cons_append, step, Option.bind_some, out]
      rw [List.append_assoc] at ih ⊢
      simp only [app] at ih ⊢
      rw [ih, hidx]
    | N =>
      have ih := run_word C hL w r _ hi'
      simp only [List.length_cons, run, List.cons_append, step, Option.bind_some, out]
      rw [ih, hidx]

theorem out_append (C : CyclicTagSystem) :
    ∀ (u v : List Sym) (i : Nat), i < C.appendants.length →
      C.out i (u ++ v) = C.out i u ++ C.out ((i + u.length) % C.appendants.length) v
  | [], v, i, hi => by simp [out, Nat.mod_eq_of_lt hi]
  | σ :: u, v, i, hi => by
    have hL : 0 < C.appendants.length := by omega
    have ih := out_append C u v ((i + 1) % C.appendants.length) (Nat.mod_lt _ hL)
    have hidx : ((i + 1) % C.appendants.length + u.length) % C.appendants.length
        = (i + (u.length + 1)) % C.appendants.length := by
      rw [Nat.mod_add_mod]; congr 1; omega
    cases σ <;> simp only [List.cons_append, out, List.length_cons, ih, hidx, List.append_assoc]

theorem out_replicate_N (C : CyclicTagSystem) : ∀ (k i : Nat), C.out i (List.replicate k .N) = []
  | 0, _ => rfl
  | k + 1, i => by simp only [List.replicate_succ, out]; exact out_replicate_N C k _

end CyclicTagSystem

section Construction
variable {m s : Nat} (T : TagSystem (Phi m s)) (ord : List (Phi m s))

def encSym (φ : Phi m s) : List Sym := encodeSymbol (paddedSize ord.length) (ord.idxOf φ + 1)

theorem encodeTape_eq (tape : List (Phi m s)) : encodeTape ord tape = tape.flatMap (encSym ord) := rfl

theorem app_lt {j : Nat} (hj : j < ord.length) :
    (cyclicOfTag T ord).app j = (T.rule ord[j]).flatMap (encSym ord) := by
  simp only [CyclicTagSystem.app, cyclicOfTag, List.getD_eq_getElem?_getD]
  rw [List.append_assoc, List.getElem?_append_left (by simpa using hj)]
  simp [List.getElem?_eq_getElem hj]; rfl

theorem app_ge {j : Nat} (hj : ord.length ≤ j) : (cyclicOfTag T ord).app j = [] := by
  simp only [CyclicTagSystem.app, cyclicOfTag, List.getD_eq_getElem?_getD]
  rw [List.append_assoc, List.getElem?_append_right (by simpa using hj)]
  simp only [List.getElem?_append, List.getElem?_replicate, List.length_replicate]
  split <;> (try split) <;> simp

theorem encSym_length (hord : ∀ φ, φ ∈ ord) (φ : Phi m s) : (encSym ord φ).length = paddedSize ord.length := by
  have h1 := List.idxOf_lt_length_of_mem (hord φ)
  have h2 := paddedSize_ge ord.length
  simp [encSym, encodeSymbol]; omega

theorem out_encSym (hord : ∀ φ, φ ∈ ord) (φ : Phi m s) (i : Nat)
    (hi : i + paddedSize ord.length ≤ (cyclicOfTag T ord).appendants.length) :
    (cyclicOfTag T ord).out i (encSym ord φ) = (cyclicOfTag T ord).app (i + ord.idxOf φ) := by
  have h1 := List.idxOf_lt_length_of_mem (hord φ)
  have h2 := paddedSize_ge ord.length
  have hL : i < (cyclicOfTag T ord).appendants.length := by omega
  simp only [encSym, encodeSymbol, Nat.add_sub_cancel]
  rw [CyclicTagSystem.out_append _ _ _ _ hL, CyclicTagSystem.out_append _ _ _ _ hL,
    CyclicTagSystem.out_replicate_N, List.length_replicate,
    Nat.mod_eq_of_lt (show i + ord.idxOf φ < _ by omega)]
  simp only [CyclicTagSystem.out, CyclicTagSystem.out_replicate_N, List.nil_append, List.append_nil]

theorem flatMap_encSym_length (hord : ∀ φ, φ ∈ ord) :
    ∀ l : List (Phi m s), (l.flatMap (encSym ord)).length = l.length * paddedSize ord.length
  | [] => by simp
  | y :: l => by
    rw [List.flatMap_cons, List.length_append, encSym_length ord hord, flatMap_encSym_length hord l,
      List.length_cons, Nat.succ_mul]; omega

theorem out_blocks_pos (hord : ∀ φ, φ ∈ ord) (hs : 1 ≤ s) (hP : 0 < ord.length) :
    ∀ (ys : List (Phi m s)) (b : Nat), 1 ≤ b → b + ys.length ≤ s →
      (cyclicOfTag T ord).out (b * paddedSize ord.length) (ys.flatMap (encSym ord)) = []
  | [], _, _, _ => by simp [CyclicTagSystem.out]
  | y :: ys, b, hb, hlen => by
    have hP' : ord.length ≤ paddedSize ord.length := paddedSize_ge _
    have hL := cyclicOfTag_length T ord hs
    have hb1 : (b + 1) * paddedSize ord.length ≤ s * paddedSize ord.length :=
      Nat.mul_le_mul_right _ (by simp at hlen; omega)
    rw [Nat.succ_mul] at hb1
    have hbP : 1 * paddedSize ord.length ≤ b * paddedSize ord.length := Nat.mul_le_mul_right _ hb
    have hi : b * paddedSize ord.length < (cyclicOfTag T ord).appendants.length := by rw [hL]; omega
    rw [List.flatMap_cons, CyclicTagSystem.out_append _ _ _ _ hi,
      out_encSym T ord hord y _ (by rw [hL]; omega), app_ge T ord (by omega), encSym_length ord hord,
      List.nil_append]
    cases ys with
    | nil => simp [CyclicTagSystem.out]
    | cons z zs =>
      have hb2 : (b + 1) * paddedSize ord.length + 1 * paddedSize ord.length ≤ s * paddedSize ord.length := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by simp at hlen; omega)
      rw [hL, Nat.mod_eq_of_lt (by rw [Nat.succ_mul] at hb2; omega), ← Nat.succ_mul]
      exact out_blocks_pos hord hs hP (z :: zs) (b + 1) (by omega) (by simp at hlen ⊢; omega)

theorem run_tagStep (hord : ∀ φ, φ ∈ ord) (hs : 1 ≤ s) (hdel : T.deletion = s) (hP : 0 < ord.length)
    {tape tape' : List (Phi m s)} (h : T.step tape = some tape') :
    (cyclicOfTag T ord).run (s * paddedSize ord.length) (0, encodeTape ord tape)
      = some (0, encodeTape ord tape') := by
  have hL := cyclicOfTag_length T ord hs
  have hP' : ord.length ≤ paddedSize ord.length := paddedSize_ge _
  have hPpos : 0 < paddedSize ord.length := by omega
  have hLpos : 0 < (cyclicOfTag T ord).appendants.length := by rw [hL]; exact Nat.mul_pos (by omega) hPpos
  match tape, h with
  | x :: xs, h =>
    simp only [TagSystem.step, hdel] at h
    split at h
    · rename_i hle
      cases h
      have hsplit := congrArg (List.flatMap (encSym ord)) (List.take_append_drop (s - 1) xs)
      rw [List.flatMap_append] at hsplit
      have hw : encodeTape ord (x :: xs) = (encSym ord x ++ (xs.take (s - 1)).flatMap (encSym ord))
          ++ (xs.drop (s - 1)).flatMap (encSym ord) := by
        rw [encodeTape_eq, List.flatMap_cons, List.append_assoc, hsplit]
      have hlen : (encSym ord x ++ (xs.take (s - 1)).flatMap (encSym ord)).length = s * paddedSize ord.length := by
        rw [List.length_append, encSym_length ord hord, flatMap_encSym_length ord hord, List.length_take,
          Nat.min_eq_left (by omega)]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
        rw [show 1 + k - 1 = k by omega, Nat.add_mul, Nat.one_mul]
      have hrun := CyclicTagSystem.run_word _ hLpos
        (encSym ord x ++ (xs.take (s - 1)).flatMap (encSym ord)) ((xs.drop (s - 1)).flatMap (encSym ord)) 0 hLpos
      rw [hlen, ← hw, Nat.zero_add, hL, Nat.mod_self] at hrun
      rw [hrun, CyclicTagSystem.out_append _ _ _ _ hLpos,
        out_encSym T ord hord x 0 (by rw [hL, Nat.zero_add]; exact Nat.le_mul_of_pos_left _ (by omega)), Nat.zero_add,
        app_lt T ord (List.idxOf_lt_length_of_mem (hord x)), List.getElem_idxOf, encSym_length ord hord, Nat.zero_add]
      have hX : (cyclicOfTag T ord).out (paddedSize ord.length % (cyclicOfTag T ord).appendants.length)
          ((xs.take (s - 1)).flatMap (encSym ord)) = [] := by
        rcases Nat.lt_or_ge 1 s with h2 | h2
        · have hmul : 1 * paddedSize ord.length < s * paddedSize ord.length := Nat.mul_lt_mul_of_pos_right h2 hPpos
          rw [hL, Nat.mod_eq_of_lt (by omega), ← Nat.one_mul (paddedSize ord.length)]
          exact out_blocks_pos T ord hord hs hP _ 1 (Nat.le_refl _)
            (by rw [List.length_take, Nat.min_eq_left (by omega)]; omega)
        · rw [show s - 1 = 0 by omega, List.take_zero]; rfl
      rw [hX, List.append_nil, encodeTape_eq, List.flatMap_append]
    · cases h


theorem run_tagRun (hord : ∀ φ, φ ∈ ord) (hs : 1 ≤ s) (hdel : T.deletion = s) (hP : 0 < ord.length)
    (tape : List (Phi m s)) : ∀ (k : Nat) (t : List (Phi m s)), T.run k tape = some t →
      (cyclicOfTag T ord).run (k * (s * paddedSize ord.length)) (0, encodeTape ord tape) = some (0, encodeTape ord t)
  | 0, t, h => by simp [TagSystem.run] at h; subst h; simp [CyclicTagSystem.run]
  | k + 1, t, h => by
    simp only [TagSystem.run] at h
    cases hk : T.run k tape with
    | none => rw [hk] at h; cases h
    | some u =>
      rw [hk] at h
      rw [Nat.succ_mul, CyclicTagSystem.run_add, run_tagRun hord hs hdel hP tape k u hk]
      exact run_tagStep T ord hord hs hdel hP h

theorem halts_of_exhausts (hord : ∀ φ, φ ∈ ord) (hs : 1 ≤ s) (hdel : T.deletion = s) (hP : 0 < ord.length)
    (tape : List (Phi m s)) (h : (cyclicOfTag T ord).Exhausts (encodeTape ord tape)) : T.HaltsFrom tape := by
  obtain ⟨n, hn⟩ := h
  refine Classical.byContradiction fun hne => ?_
  have hsome : ∃ t, T.run n tape = some t := by
    cases h' : T.run n tape with
    | none => exact absurd ⟨n, h'⟩ hne
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t, ht⟩ := hsome
  have hP' : ord.length ≤ paddedSize ord.length := paddedSize_ge _
  have hle : n ≤ n * (s * paddedSize ord.length) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  have := CyclicTagSystem.run_none_le _ hle hn
  rw [run_tagRun T ord hord hs hdel hP tape n t ht] at this
  cases this

theorem exhausts_of_halts_clean (hord : ∀ φ, φ ∈ ord) (hs : 1 ≤ s) (hdel : T.deletion = s) (hP : 0 < ord.length)
    (tape t : List (Phi m s)) (k : Nat) (hk : T.run k tape = some t) (hstop : T.step t = none)
    (hclean : ∀ x xs, t = x :: xs → T.rule x = []) :
    (cyclicOfTag T ord).Exhausts (encodeTape ord tape) := by
  have hrun := run_tagRun T ord hord hs hdel hP tape k t hk
  have hL := cyclicOfTag_length T ord hs
  have hP' : ord.length ≤ paddedSize ord.length := paddedSize_ge _
  have hLpos : 0 < (cyclicOfTag T ord).appendants.length := by rw [hL]; exact Nat.mul_pos (by omega) (by omega)
  match t, hstop, hclean with
  | [], _, _ =>
    refine ⟨k * (s * paddedSize ord.length) + 1, ?_⟩
    rw [CyclicTagSystem.run_add, hrun]; rfl
  | x :: xs, hstop, hclean =>
    simp only [TagSystem.step, hdel] at hstop
    have hshort : xs.length + 1 < s := by
      split at hstop
      · cases hstop
      · omega
    have hw := CyclicTagSystem.run_word _ hLpos (encodeTape ord (x :: xs)) [] 0 hLpos
    rw [List.append_nil] at hw
    have hout : (cyclicOfTag T ord).out 0 (encodeTape ord (x :: xs)) = [] := by
      rw [encodeTape_eq, List.flatMap_cons, CyclicTagSystem.out_append _ _ _ _ hLpos,
        out_encSym T ord hord x 0 (by rw [hL, Nat.zero_add]; exact Nat.le_mul_of_pos_left _ (by omega)),
        Nat.zero_add, app_lt T ord (List.idxOf_lt_length_of_mem (hord x)), List.getElem_idxOf,
        hclean x xs rfl, List.flatMap_nil, List.nil_append, encSym_length ord hord, Nat.zero_add]
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hmul : 1 * paddedSize ord.length < s * paddedSize ord.length :=
          Nat.mul_lt_mul_of_pos_right (by simp at hshort; omega) (by omega)
        rw [hL, Nat.mod_eq_of_lt (by omega), ← Nat.one_mul (paddedSize ord.length)]
        exact out_blocks_pos T ord hord hs hP _ 1 (Nat.le_refl _) (by simp at hshort ⊢; omega)
    rw [hout] at hw
    refine ⟨k * (s * paddedSize ord.length) + ((encodeTape ord (x :: xs)).length + 1), ?_⟩
    rw [CyclicTagSystem.run_add, hrun, Option.bind_some, CyclicTagSystem.run_add, hw]; rfl

end Construction

end Rule110
