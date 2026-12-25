import Rule110.Machine.TagRules
import Rule110.Machine.TagToCyclic

namespace Rule110

def TM.sym (M : TM) (σ : Fin M.t) : Fin (M.t + 2) := ⟨σ.val, by omega⟩

def TM.number (M : TM) (l : List (Fin M.t)) (top : Nat) : Nat :=
  l.foldr (fun σ n => (M.t + 2) * n + (M.t + 2 - idx σ)) top

def TM.pushNum (M : TM) (n : Nat) (σ : Fin M.t) : Nat := (M.t + 2) * n + (M.t + 2 - idx σ)

def TM.popSym (M : TM) (n : Nat) : Fin (M.t + 2) := ⟨M.t + 1 - n % (M.t + 2), by omega⟩

def canonTape (M : TM) (q : Fin M.m) (c : Fin (M.t + 2)) (A B : Nat) : List (Phi M.m (M.t + 2)) :=
  ((List.finRange (M.t + 2)).drop c.val).map (Phi.Hσ q)
    ++ (List.replicate A ((List.finRange (M.t + 2)).map (Phi.Lσ q))).flatten
    ++ (List.replicate B ((List.finRange (M.t + 2)).map (Phi.Rσ q))).flatten

def TMConfig.leftFirst {M : TM} (cfg : TMConfig M) : Fin M.t :=
  cfg.a.reverse.head (by simpa using cfg.a_nonempty)

def TMConfig.rightFirst {M : TM} (cfg : TMConfig M) : Fin M.t := cfg.e.head cfg.e_nonempty

def TMConfig.leftRest {M : TM} (cfg : TMConfig M) : Nat := M.number (cfg.a.reverse.drop 1) 1

def TMConfig.rightRest {M : TM} (cfg : TMConfig M) : Nat := M.number (cfg.e.drop 1) 0

def tapeStream {α : Type} (near per : List α) (h : per ≠ []) (k : Nat) : α :=
  near[k]?.getD (per[(k - near.length) % per.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr h)))

def Represents (M : TM) (cfg : TMConfig M) (q : Fin M.m) (c : Fin (M.t + 2)) (A B : Nat)
    (st : Fin M.m × Int × (Int → Fin M.t)) : Prop :=
  q = st.1 ∧ ∃ left right : List (Fin M.t),
    (∀ k : Nat, st.2.2 (st.2.1 - 1 - k) = tapeStream left cfg.a.reverse (by simpa using cfg.a_nonempty) k) ∧
    (∀ k : Nat, st.2.2 (st.2.1 + 1 + k) = tapeStream right cfg.e cfg.e_nonempty k) ∧
    ((c = M.sym (st.2.2 st.2.1) ∧ A = M.number left 1 ∧ B = M.number right 0) ∨
     (c.val = M.t ∧ A = 0 ∧ 0 < B ∧ st.2.2 st.2.1 = cfg.leftFirst ∧ left = cfg.a.reverse.drop 1 ∧
       B = M.number right 0) ∨
     (c.val = M.t + 1 ∧ B = 0 ∧ st.2.2 st.2.1 = cfg.rightFirst ∧ A = M.number left 1 ∧ right = cfg.e.drop 1))

def TagSystem.Live {Φ : Type} (T : TagSystem Φ) (tape : List Φ) (j : Nat) : Prop :=
  ∃ x xs, T.run j tape = some (x :: xs) ∧ T.rule x ≠ []

structure TagSystem.Goes {Φ : Type} (T : TagSystem Φ) (n : Nat) (x y : List Φ) : Prop where
  run : T.run n x = some y
  live : ∀ j, j < n → T.Live x j

theorem TagSystem.run_add {Φ : Type} (T : TagSystem Φ) {n : Nat} {x y : List Φ} (h : T.run n x = some y) :
    ∀ m, T.run (n + m) x = T.run m y
  | 0 => by simpa [TagSystem.run] using h
  | m + 1 => by
    show T.run ((n + m) + 1) x = T.run (m + 1) y
    simp only [TagSystem.run, T.run_add h m]

theorem TagSystem.Goes.trans {Φ : Type} {T : TagSystem Φ} {n m : Nat} {x y z : List Φ}
    (h : T.Goes n x y) (h' : T.Goes m y z) : T.Goes (n + m) x z := by
  refine ⟨by rw [T.run_add h.run]; exact h'.run, fun j hj => ?_⟩
  by_cases hjn : j < n
  · exact h.live j hjn
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hjn)
    obtain ⟨w, ws, hw, hr⟩ := h'.live i (by omega)
    exact ⟨w, ws, by rw [T.run_add h.run]; exact hw, hr⟩

def passReads {Φ : Type} (s : Nat) : Nat → List Φ → List Φ
  | _, [] => []
  | 0, x :: xs => x :: passReads s (s - 1) xs
  | p + 1, _ :: xs => passReads s p xs

def passOffset {Φ : Type} (s : Nat) : Nat → List Φ → Nat
  | p, [] => p
  | 0, _ :: xs => passOffset s (s - 1) xs
  | p + 1, _ :: xs => passOffset s p xs

theorem passReads_append {Φ : Type} (s : Nat) (Y : List Φ) : ∀ (X : List Φ) (p : Nat),
    passReads s p (X ++ Y) = passReads s p X ++ passReads s (passOffset s p X) Y
  | [], p => by simp [passReads, passOffset]
  | x :: xs, 0 => by simp [passReads, passOffset, passReads_append s Y xs]
  | x :: xs, p + 1 => by simp [passReads, passOffset, passReads_append s Y xs]

theorem passOffset_append {Φ : Type} (s : Nat) (Y : List Φ) : ∀ (X : List Φ) (p : Nat),
    passOffset s p (X ++ Y) = passOffset s (passOffset s p X) Y
  | [], p => by simp [passOffset]
  | x :: xs, 0 => by simp [passOffset, passOffset_append s Y xs]
  | x :: xs, p + 1 => by simp [passOffset, passOffset_append s Y xs]

theorem pass_skip {Φ : Type} (s : Nat) : ∀ (X : List Φ) (p : Nat), X.length ≤ p →
    passReads s p X = [] ∧ passOffset s p X = p - X.length
  | [], p, _ => by simp [passReads, passOffset]
  | x :: xs, 0, h => by simp at h
  | x :: xs, p + 1, h => by
    have ih := pass_skip s xs p (by simpa using h)
    simp [passReads, passOffset, ih.1, ih.2]

theorem pass_one {Φ : Type} (s : Nat) : ∀ (X : List Φ) (p : Nat) (h : p < X.length), X.length ≤ p + s →
    passReads s p X = [X[p]] ∧ passOffset s p X = p + s - X.length
  | [], p, h, _ => by simp at h
  | x :: xs, 0, _, hs => by
    simp only [List.length_cons] at hs
    have ih := pass_skip s xs (s - 1) (by omega)
    refine ⟨by simp [passReads, ih.1], ?_⟩
    simp only [passOffset, ih.2, List.length_cons]; omega
  | x :: xs, p + 1, h, hs => by
    simp only [List.length_cons] at h hs
    have ih := pass_one s xs p (by omega) (by omega)
    refine ⟨by simp [passReads, ih.1], ?_⟩
    simp only [passOffset, ih.2, List.length_cons]; omega

theorem pass_blocks {Φ : Type} (s : Nat) (X : List Φ) (hX : X.length = s) (p : Nat) (hp : p < s) : ∀ A : Nat,
    passReads s p (List.replicate A X).flatten = List.replicate A (X[p]'(by omega)) ∧
      passOffset s p (List.replicate A X).flatten = p
  | 0 => by simp [passReads, passOffset]
  | A + 1 => by
    have ih := pass_blocks s X hX p hp A
    have h1 := pass_one s X p (by omega) (by omega)
    have h2 : passOffset s p X = p := by rw [h1.2]; omega
    rw [List.replicate_succ, List.flatten_cons, passReads_append, passOffset_append, h2, h1.1, ih.1, ih.2]
    exact ⟨by simp [List.replicate_succ], rfl⟩

theorem pass_const {Φ : Type} (s : Nat) (x : Φ) (p : Nat) (hp : p < s) (k : Nat) :
    passReads s p (List.replicate (s * k) x) = List.replicate k x ∧
      passOffset s p (List.replicate (s * k) x) = p := by
  have h := pass_blocks s (List.replicate s x) List.length_replicate p hp k
  rw [List.flatten_replicate_replicate, Nat.mul_comm, List.getElem_replicate] at h
  exact h

theorem pass_const_one {Φ : Type} (s : Nat) (x : Φ) (p n : Nat) (h : p < n) (hn : n ≤ p + s) :
    passReads s p (List.replicate n x) = [x] ∧ passOffset s p (List.replicate n x) = p + s - n := by
  have h' := pass_one s (List.replicate n x) p (by simpa using h) (by simpa using hn)
  simpa using h'

theorem TagSystem.run_succ_step {Φ : Type} (T : TagSystem Φ) (x : List Φ) : ∀ k,
    T.run (k + 1) x = (T.step x).bind (T.run k)
  | 0 => by
    simp only [TagSystem.run]
    cases T.step x <;> rfl
  | k + 1 => by
    rw [TagSystem.run, T.run_succ_step x k]
    cases T.step x with
    | none => rfl
    | some y => simp only [Option.bind_some, TagSystem.run]

theorem TagSystem.Goes.cons {Φ : Type} {T : TagSystem Φ} {n : Nat} {x : Φ} {xs z : List Φ}
    (hl : T.deletion ≤ xs.length + 1) (hr : T.rule x ≠ [])
    (h : T.Goes n (xs.drop (T.deletion - 1) ++ T.rule x) z) : T.Goes (n + 1) (x :: xs) z := by
  have hs : T.step (x :: xs) = some (xs.drop (T.deletion - 1) ++ T.rule x) := by
    simp only [TagSystem.step, ite_eq_left hl]
  refine ⟨by rw [T.run_succ_step, hs]; exact h.run, fun j hj => ?_⟩
  cases j with
  | zero => exact ⟨x, xs, rfl, hr⟩
  | succ j =>
    obtain ⟨w, ws, hw, hr'⟩ := h.live j (by omega)
    exact ⟨w, ws, by rw [T.run_succ_step, hs]; exact hw, hr'⟩

theorem TagSystem.Goes.refl {Φ : Type} (T : TagSystem Φ) (x : List Φ) : T.Goes 0 x x :=
  ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

theorem TagSystem.pass_full {Φ : Type} (T : TagSystem Φ) (hs : 0 < T.deletion) : ∀ (W : List Φ) (p : Nat) (V : List Φ),
    T.deletion ≤ V.length → (∀ x ∈ passReads T.deletion p W, T.rule x ≠ []) →
    T.Goes (passReads T.deletion p W).length ((W ++ V).drop p)
      ((V ++ (passReads T.deletion p W).flatMap T.rule).drop (passOffset T.deletion p W))
  | [], p, V, _, _ => by
    simp only [passReads, passOffset, List.length_nil, List.flatMap_nil, List.append_nil, List.nil_append]
    exact .refl _ _
  | x :: xs, p + 1, V, hV, hr => by
    simp only [passReads, passOffset, List.cons_append, List.drop_succ_cons] at hr ⊢
    exact T.pass_full hs xs p V hV hr
  | x :: xs, 0, V, hV, hr => by
    simp only [passReads, passOffset, List.cons_append, List.drop_zero, List.length_cons, List.flatMap_cons] at hr ⊢
    refine .cons (by rw [List.length_append]; omega) (hr x List.mem_cons_self) ?_
    rw [← List.drop_append_of_le_length (by rw [List.length_append]; omega), List.append_assoc,
      ← List.append_assoc V]
    exact T.pass_full hs xs (T.deletion - 1) (V ++ T.rule x) (by rw [List.length_append]; omega)
      (fun y hy => hr y (List.mem_cons_of_mem _ hy))

theorem TagSystem.pass {Φ : Type} (T : TagSystem Φ) (hs : 0 < T.deletion) : ∀ (W : List Φ) (p : Nat),
    T.deletion + p ≤ W.length →
    (∀ x, (passReads T.deletion p W).head? = some x → T.deletion ≤ (T.rule x).length) →
    (∀ x ∈ passReads T.deletion p W, T.rule x ≠ []) →
    T.Goes (passReads T.deletion p W).length (W.drop p)
      (((passReads T.deletion p W).flatMap T.rule).drop (passOffset T.deletion p W))
  | [], p, hl, _, _ => by simp at hl; omega
  | x :: xs, p + 1, hl, hf, hr => by
    simp only [passReads, passOffset, List.drop_succ_cons] at hf hr ⊢
    exact T.pass hs xs p (by simp only [List.length_cons] at hl; omega) hf hr
  | x :: xs, 0, hl, hf, hr => by
    simp only [passReads, passOffset, List.drop_zero, List.length_cons, List.flatMap_cons] at hl hf hr ⊢
    have hx := hf x rfl
    refine .cons (by omega) (hr x List.mem_cons_self) ?_
    rw [← List.drop_append_of_le_length (by omega)]
    exact T.pass_full hs xs (T.deletion - 1) (T.rule x) hx (fun y hy => hr y (List.mem_cons_of_mem _ hy))

theorem TagSystem.pass_halt {Φ : Type} (T : TagSystem Φ) : ∀ (W : List Φ) (p : Nat),
    (∀ x ∈ passReads T.deletion p W, T.rule x = []) →
    ∀ k u x xs, T.run k (W.drop p) = some u → u = x :: xs → T.rule x = []
  | [], p, _, k, u, x, xs, h, hu => by
    subst hu
    rw [List.drop_nil] at h
    cases k with
    | zero => cases h
    | succ k => rw [T.run_succ_step] at h; cases h
  | y :: ys, p + 1, hr, k, u, x, xs, h, hu => by
    simp only [passReads] at hr
    exact T.pass_halt ys p hr k u x xs (by simpa using h) hu
  | y :: ys, 0, hr, k, u, x, xs, h, hu => by
    simp only [passReads] at hr
    cases k with
    | zero =>
      have e : y :: ys = x :: xs := hu ▸ Option.some.inj h
      obtain ⟨rfl, -⟩ := List.cons.inj e
      exact hr y List.mem_cons_self
    | succ k =>
      rw [T.run_succ_step] at h
      simp only [List.drop_zero, TagSystem.step] at h
      split at h
      · rw [hr y List.mem_cons_self, List.append_nil, Option.bind_some] at h
        exact T.pass_halt ys (T.deletion - 1) (fun z hz => hr z (List.mem_cons_of_mem _ hz)) k u x xs h hu
      · cases h

theorem foldl_add_sum : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.sum
  | [], a => by simp
  | x :: xs, a => by rw [List.foldl_cons, foldl_add_sum xs, List.sum_cons]; omega

theorem weightedSum_shift (s : Nat) : ∀ (xs : List Nat) (n k : Nat),
    ((xs.zipIdx (n + 1)).map fun p : Nat × Nat => (s - p.1) * s ^ (k + p.2)).sum
      = s * ((xs.zipIdx n).map fun p : Nat × Nat => (s - p.1) * s ^ (k + p.2)).sum
  | [], n, k => by simp
  | x :: xs, n, k => by
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
    rw [weightedSum_shift s xs (n + 1) k, Nat.mul_add, ← Nat.add_assoc, Nat.pow_succ,
      Nat.mul_comm (s ^ (k + n)) s, Nat.mul_left_comm]

theorem weightedSum_nil (s k : Nat) : weightedSum s [] k = 0 := rfl

theorem weightedSum_cons (s x k : Nat) (xs : List Nat) :
    weightedSum s (x :: xs) k = (s - x) * s ^ k + s * weightedSum s xs k := by
  simp only [weightedSum, foldl_add_sum, Nat.zero_add, List.zipIdx_cons, List.map_cons, List.sum_cons, Nat.add_zero]
  rw [weightedSum_shift s xs 0 k]

theorem number_weightedSum (M : TM) (top : Nat) : ∀ l : List (Fin M.t),
    (M.t + 2) * M.number l top = weightedSum (M.t + 2) (l.map idx) 1 + (M.t + 2) ^ (l.length + 1) * top
  | [] => by
    show (M.t + 2) * top = 0 + (M.t + 2) ^ 1 * top
    rw [Nat.pow_one, Nat.zero_add]
  | σ :: l => by
    show (M.t + 2) * ((M.t + 2) * M.number l top + (M.t + 2 - idx σ)) = _
    rw [List.map_cons, weightedSum_cons, List.length_cons, Nat.pow_succ (M.t + 2) (l.length + 1), Nat.pow_one,
      number_weightedSum M top l]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (M.t + 2 - idx σ) (M.t + 2),
      Nat.mul_comm ((M.t + 2) ^ (l.length + 1)) (M.t + 2), Nat.mul_assoc (M.t + 2) _ top]
    omega

def hBlock (M : TM) (q : Fin M.m) : List (Phi M.m (M.t + 2)) := (List.finRange (M.t + 2)).map (Phi.Hσ q)

def lBlock (M : TM) (q : Fin M.m) : List (Phi M.m (M.t + 2)) := (List.finRange (M.t + 2)).map (Phi.Lσ q)

def rBlock (M : TM) (q : Fin M.m) : List (Phi M.m (M.t + 2)) := (List.finRange (M.t + 2)).map (Phi.Rσ q)

theorem hBlock_length (M : TM) (q : Fin M.m) : (hBlock M q).length = M.t + 2 := by simp [hBlock]

theorem lBlock_length (M : TM) (q : Fin M.m) : (lBlock M q).length = M.t + 2 := by simp [lBlock]

theorem rBlock_length (M : TM) (q : Fin M.m) : (rBlock M q).length = M.t + 2 := by simp [rBlock]

theorem blocks_length (M : TM) (_q : Fin M.m) (A : Nat) (X : List (Phi M.m (M.t + 2))) (hX : X.length = M.t + 2) :
    (List.replicate A X).flatten.length = (M.t + 2) * A := by
  rw [List.length_flatten, List.map_replicate, List.sum_replicate_nat, hX, Nat.mul_comm]

theorem canonTape_eq (M : TM) (q : Fin M.m) (c : Fin (M.t + 2)) (A B : Nat) :
    canonTape M q c A B
      = (hBlock M q ++ (List.replicate A (lBlock M q)).flatten ++ (List.replicate B (rBlock M q)).flatten).drop
          c.val := by
  have h : c.val ≤ (hBlock M q).length := by rw [hBlock_length]; omega
  rw [List.append_assoc, List.drop_append_of_le_length h, ← List.append_assoc]
  unfold canonTape hBlock lBlock rBlock
  rw [List.map_drop]

theorem canon_reads (M : TM) (q : Fin M.m) (c : Fin (M.t + 2)) (A B : Nat) :
    passReads (M.t + 2) c.val
        (hBlock M q ++ (List.replicate A (lBlock M q)).flatten ++ (List.replicate B (rBlock M q)).flatten)
      = Phi.Hσ q c :: (List.replicate A (Phi.Lσ q c) ++ List.replicate B (Phi.Rσ q c)) ∧
    passOffset (M.t + 2) c.val
        (hBlock M q ++ (List.replicate A (lBlock M q)).flatten ++ (List.replicate B (rBlock M q)).flatten)
      = c.val := by
  have hc := c.isLt
  have hH := pass_one (M.t + 2) (hBlock M q) c.val (by rw [hBlock_length]; omega) (by rw [hBlock_length]; omega)
  have hH2 : passOffset (M.t + 2) c.val (hBlock M q) = c.val := by rw [hH.2, hBlock_length]; omega
  have hL := pass_blocks (M.t + 2) (lBlock M q) (lBlock_length M q) c.val hc A
  have hR := pass_blocks (M.t + 2) (rBlock M q) (rBlock_length M q) c.val hc B
  simp only [passReads_append, passOffset_append, hH2, hH.1, hL.1, hL.2, hR.1, hR.2]
  refine ⟨?_, trivial⟩
  simp [hBlock, lBlock, rBlock]

theorem number_pos (M : TM) : ∀ l : List (Fin M.t), 0 < M.number l 1
  | [] => Nat.one_pos
  | σ :: l => by
    show 0 < (M.t + 2) * M.number l 1 + (M.t + 2 - idx σ)
    have := Nat.mul_pos (show 0 < M.t + 2 by omega) (number_pos M l)
    omega

theorem headD_map_idx {n : Nat} : ∀ (l : List (Fin n)) (h : l ≠ []), (l.map idx).headD 1 = (l.head h).val + 1
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem plain_flat (M : TM) (cfg : TMConfig M) (q : Fin M.m) (A B : Nat) :
    (Phi.H q :: (List.replicate A (Phi.L q) ++ List.replicate B (Phi.R q))).flatMap (tagOfTM M cfg).rule
      = hBlock M q ++ (List.replicate A (lBlock M q)).flatten ++ (List.replicate B (rBlock M q)).flatten := by
  rw [List.flatMap_cons, List.flatMap_append, List.flatMap_replicate, List.flatMap_replicate, ← List.append_assoc]
  rfl

theorem plain_pass (M : TM) (cfg : TMConfig M) (q : Fin M.m) (p h A n : Nat) (c : Fin (M.t + 2))
    (_hp : p < M.t + 2) (h1 : p < h) (h2 : h ≤ p + (M.t + 2)) (hA : 0 < A)
    (hn : n % (M.t + 2) ≤ p + (M.t + 2) - h) (hc : c.val = p + (M.t + 2) - h - n % (M.t + 2)) :
    ∃ m, 0 < m ∧ (tagOfTM M cfg).Goes m
      ((List.replicate h (Phi.H q) ++ List.replicate ((M.t + 2) * A) (Phi.L q) ++ List.replicate n (Phi.R q)).drop p)
      (canonTape M q c A (n / (M.t + 2))) := by
  have hsA : M.t + 2 ≤ (M.t + 2) * A := Nat.le_mul_of_pos_right _ hA
  have hsplit : List.replicate n (Phi.R q : Phi M.m (M.t + 2))
      = List.replicate ((M.t + 2) * (n / (M.t + 2))) (Phi.R q) ++ List.replicate (n % (M.t + 2)) (Phi.R q) := by
    rw [List.replicate_append_replicate, Nat.div_add_mod]
  have hH := pass_const_one (M.t + 2) (Phi.H q : Phi M.m (M.t + 2)) p h h1 h2
  have hr : p + (M.t + 2) - h < M.t + 2 := by omega
  have hL := pass_const (M.t + 2) (Phi.L q : Phi M.m (M.t + 2)) _ hr A
  have hR := pass_const (M.t + 2) (Phi.R q : Phi M.m (M.t + 2)) _ hr (n / (M.t + 2))
  have hS := pass_skip (M.t + 2) (List.replicate (n % (M.t + 2)) (Phi.R q : Phi M.m (M.t + 2)))
    (p + (M.t + 2) - h) (by rw [List.length_replicate]; exact hn)
  have hreads : passReads (M.t + 2) p
        (List.replicate h (Phi.H q : Phi M.m (M.t + 2)) ++ List.replicate ((M.t + 2) * A) (Phi.L q)
          ++ List.replicate n (Phi.R q))
        = Phi.H q :: (List.replicate A (Phi.L q) ++ List.replicate (n / (M.t + 2)) (Phi.R q)) ∧
      passOffset (M.t + 2) p
        (List.replicate h (Phi.H q : Phi M.m (M.t + 2)) ++ List.replicate ((M.t + 2) * A) (Phi.L q)
          ++ List.replicate n (Phi.R q)) = c.val := by
    rw [hsplit]
    simp only [passReads_append, passOffset_append, hH.1, hH.2, hL.1, hL.2, hR.1, hR.2, hS.1, hS.2,
      List.length_replicate, List.append_nil]
    exact ⟨by simp, hc.symm⟩
  have hg := (tagOfTM M cfg).pass (Nat.succ_pos _)
    (List.replicate h (Phi.H q) ++ List.replicate ((M.t + 2) * A) (Phi.L q) ++ List.replicate n (Phi.R q)) p
    (by
      show M.t + 2 + p ≤ _
      simp only [List.length_append, List.length_replicate]; omega)
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads.1] at hx
      obtain rfl := Option.some.inj hx
      exact Nat.le_of_eq (check_tagRule_H_length M cfg q).symm)
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads.1] at hx
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx
      refine List.ne_nil_of_length_pos ?_
      rcases hx with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Nat.lt_of_lt_of_eq (Nat.succ_pos _) (check_tagRule_H_length M cfg q).symm
      · exact Nat.lt_of_lt_of_eq (Nat.succ_pos _) (check_tagRule_L_length M cfg q).symm
      · exact Nat.lt_of_lt_of_eq (Nat.succ_pos _) (check_tagRule_R_length M cfg q).symm)
  rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads.1, hreads.2, plain_flat, ← canonTape_eq] at hg
  exact ⟨_, Nat.succ_pos _, hg⟩

theorem r_pass (M : TM) (cfg : TMConfig M) (q : Fin M.m) (p k : Nat) (V : List (Phi M.m (M.t + 2)))
    (hp : p < M.t + 2) (hV : M.t + 2 ≤ V.length) :
    (tagOfTM M cfg).Goes k ((List.replicate ((M.t + 2) * k) (Phi.R q) ++ V).drop p)
      ((V ++ (List.replicate k (rBlock M q)).flatten).drop p) := by
  have h := pass_const (M.t + 2) (Phi.R q : Phi M.m (M.t + 2)) p hp k
  have hg := (tagOfTM M cfg).pass_full (Nat.succ_pos _) (List.replicate ((M.t + 2) * k) (Phi.R q)) p V hV
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, h.1] at hx
      obtain ⟨-, rfl⟩ := List.mem_replicate.mp hx
      exact List.ne_nil_of_length_pos
        (Nat.lt_of_lt_of_eq (Nat.succ_pos _) (check_tagRule_R_length M cfg q).symm))
  rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, h.1, h.2, List.length_replicate,
    List.flatMap_replicate] at hg
  exact hg

theorem symKind_leftEnd {t : Nat} (j : Fin (t + 2)) (h : j.val = t) : symKind t j = .leftMarker := by
  unfold symKind
  rw [dite_eq_right (by omega), ite_eq_left h]

theorem symKind_rightEnd {t : Nat} (j : Fin (t + 2)) (h : j.val = t + 1) : symKind t j = .rightMarker := by
  unfold symKind
  rw [dite_eq_right (by omega), ite_eq_right (by omega)]

theorem run_initial (M : TM) (cfg : TMConfig M) :
    ∃ n, (tagOfTM M cfg).Goes n (tagTape M cfg)
      (canonTape M cfg.γ (M.sym cfg.c) (M.number cfg.b.reverse 1) (M.number cfg.d 0)) := by
  have hc := cfg.c.isLt
  have hA : (M.t + 2) ^ (cfg.b.length + 1) + weightedSum (M.t + 2) cfg.bIdx 1
      = (M.t + 2) * M.number cfg.b.reverse 1 := by
    rw [number_weightedSum, List.length_reverse, Nat.mul_one, Nat.add_comm]; rfl
  have hB : weightedSum (M.t + 2) cfg.dIdx 1 = (M.t + 2) * M.number cfg.d 0 := by
    rw [number_weightedSum, Nat.mul_zero, Nat.add_zero]; rfl
  obtain ⟨m, -, hm⟩ := plain_pass M cfg cfg.γ 0 (1 + (M.t + 2) - idx cfg.c) (M.number cfg.b.reverse 1)
    ((M.t + 2) * M.number cfg.d 0) (M.sym cfg.c) (by omega) (by unfold idx; omega) (by unfold idx; omega)
    (number_pos M _) (by rw [Nat.mul_mod_right]; omega)
    (by rw [Nat.mul_mod_right]; show cfg.c.val = _; unfold idx; omega)
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _), ← hA, ← hB, List.drop_zero] at hm
  exact ⟨m, hm⟩


theorem run_right (M : TM) (cfg : TMConfig M) (q : Fin M.m) (σ : Fin M.t) (A B : Nat)
    (hd : M.Δ q σ = .right) (hAB : 0 < A + B) :
    ∃ n, 0 < n ∧ (tagOfTM M cfg).Goes n (canonTape M q (M.sym σ) A B)
      (canonTape M (M.Γ q σ) (M.popSym B) (M.pushNum A (M.Υ q σ)) (B / (M.t + 2))) := by
  have hσ := σ.isLt
  have hu := (M.Υ q σ).isLt
  have hk : symKind M.t (M.sym σ) = .tm σ := symKind_tm _ hσ
  have hH : (tagOfTM M cfg).rule (.Hσ q (M.sym σ))
      = List.replicate (σ.val + 1) (.H (M.Γ q σ))
        ++ List.replicate ((M.t + 2) * (M.t + 2 - idx (M.Υ q σ))) (.L (M.Γ q σ)) := by
    simp only [tagOfTM, tagRule, hk, hd]; rfl
  have hL : (tagOfTM M cfg).rule (.Lσ q (M.sym σ)) = List.replicate ((M.t + 2) * (M.t + 2)) (.L (M.Γ q σ)) := by
    simp only [tagOfTM, tagRule, hk, hd, Nat.pow_two]
  have hR : (tagOfTM M cfg).rule (.Rσ q (M.sym σ)) = List.replicate 1 (.R (M.Γ q σ)) := by
    simp only [tagOfTM, tagRule, hk, hd]; rfl
  have hreads := canon_reads M q (M.sym σ) A B
  have hA' : (M.t + 2) * (M.t + 2 - idx (M.Υ q σ)) + A * ((M.t + 2) * (M.t + 2))
      = (M.t + 2) * M.pushNum A (M.Υ q σ) := by
    unfold TM.pushNum
    rw [Nat.mul_add (M.t + 2) ((M.t + 2) * A), Nat.mul_comm A, Nat.mul_assoc, Nat.add_comm]
  have hout : (passReads (M.t + 2) (M.sym σ).val
        (hBlock M q ++ (List.replicate A (lBlock M q)).flatten ++ (List.replicate B (rBlock M q)).flatten)).flatMap
          (tagOfTM M cfg).rule
      = List.replicate (σ.val + 1) (.H (M.Γ q σ))
        ++ List.replicate ((M.t + 2) * M.pushNum A (M.Υ q σ)) (.L (M.Γ q σ))
        ++ List.replicate B (.R (M.Γ q σ)) := by
    rw [hreads.1, List.flatMap_cons, List.flatMap_append, List.flatMap_replicate, List.flatMap_replicate,
      hH, hL, hR, List.flatten_replicate_replicate, List.flatten_replicate_replicate, Nat.mul_one, ← hA',
      ← List.replicate_append_replicate (n := (M.t + 2) * (M.t + 2 - idx (M.Υ q σ)))]
    simp only [List.append_assoc]
  have hg := (tagOfTM M cfg).pass (Nat.succ_pos _)
    (hBlock M q ++ (List.replicate A (lBlock M q)).flatten ++ (List.replicate B (rBlock M q)).flatten)
    (M.sym σ).val
    (by
      show M.t + 2 + σ.val ≤ _
      rw [List.length_append, List.length_append, hBlock_length, blocks_length M q A _ (lBlock_length M q),
        blocks_length M q B _ (rBlock_length M q)]
      have := Nat.mul_pos (show 0 < M.t + 2 by omega) hAB
      rw [Nat.mul_add] at this
      have h2 : M.t + 2 ≤ (M.t + 2) * A + (M.t + 2) * B := by
        rw [← Nat.mul_add]; exact Nat.le_mul_of_pos_right _ hAB
      omega)
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads.1] at hx
      obtain rfl := Option.some.inj hx
      show M.t + 2 ≤ _
      rw [hH, List.length_append, List.length_replicate, List.length_replicate]
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by unfold idx; omega)) (Nat.le_add_left _ _))
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads.1] at hx
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx
      rcases hx with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [hH]; simp
      · rw [hL]; simp
      · rw [hR]; simp)
  rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hout, hreads.2, ← canonTape_eq] at hg
  have hpush : 0 < M.pushNum A (M.Υ q σ) := by unfold TM.pushNum idx; omega
  have hmod := Nat.mod_lt B (show 0 < M.t + 2 by omega)
  obtain ⟨m, hm0, hm⟩ := plain_pass M cfg (M.Γ q σ) σ.val (σ.val + 1) (M.pushNum A (M.Υ q σ)) B (M.popSym B)
    (by omega) (by omega) (by omega) hpush (by omega)
    (by show M.t + 1 - B % (M.t + 2) = _; omega)
  exact ⟨_, Nat.add_pos_right _ hm0, hg.trans hm⟩


theorem run_left (M : TM) (cfg : TMConfig M) (q : Fin M.m) (σ : Fin M.t) (A B : Nat)
    (hd : M.Δ q σ = .left) (hAB : 0 < A + B) :
    ∃ n, 0 < n ∧ (tagOfTM M cfg).Goes n (canonTape M q (M.sym σ) A B)
      (canonTape M (M.Γ q σ) (M.popSym A) (A / (M.t + 2)) (M.pushNum B (M.Υ q σ))) := by
  have hσ := σ.isLt
  have hu := (M.Υ q σ).isLt
  have hk : symKind M.t (M.sym σ) = .tm σ := symKind_tm _ hσ
  have hk2 : 0 < M.t + 2 - idx (M.Υ q σ) := by unfold idx; omega
  have hH : (tagOfTM M cfg).rule (.Hσ q (M.sym σ))
      = List.replicate ((M.t + 2) * (M.t + 2 - idx (M.Υ q σ))) (.Rstar (M.Γ q σ))
        ++ List.replicate (σ.val + 1) (.H (M.Γ q σ)) := by
    simp only [tagOfTM, tagRule, hk, hd]; rfl
  have hL : (tagOfTM M cfg).rule (.Lσ q (M.sym σ)) = List.replicate 1 (.L (M.Γ q σ)) := by
    simp only [tagOfTM, tagRule, hk, hd]; rfl
  have hR : (tagOfTM M cfg).rule (.Rσ q (M.sym σ)) = List.replicate ((M.t + 2) * (M.t + 2)) (.R (M.Γ q σ)) := by
    simp only [tagOfTM, tagRule, hk, hd, Nat.pow_two]
  have hreads := canon_reads M q (M.sym σ) A B
  have hB' : B * ((M.t + 2) * (M.t + 2)) = (M.t + 2) * ((M.t + 2) * B) := by
    rw [Nat.mul_comm, Nat.mul_assoc]
  have hout : (passReads (M.t + 2) (M.sym σ).val
        (hBlock M q ++ (List.replicate A (lBlock M q)).flatten ++ (List.replicate B (rBlock M q)).flatten)).flatMap
          (tagOfTM M cfg).rule
      = List.replicate ((M.t + 2) * (M.t + 2 - idx (M.Υ q σ))) (.Rstar (M.Γ q σ))
        ++ List.replicate (σ.val + 1) (.H (M.Γ q σ)) ++ List.replicate A (.L (M.Γ q σ))
        ++ List.replicate ((M.t + 2) * ((M.t + 2) * B)) (.R (M.Γ q σ)) := by
    rw [hreads.1, List.flatMap_cons, List.flatMap_append, List.flatMap_replicate, List.flatMap_replicate,
      hH, hL, hR, List.flatten_replicate_replicate, List.flatten_replicate_replicate, Nat.mul_one, hB']
    simp only [List.append_assoc]
  have hg := (tagOfTM M cfg).pass (Nat.succ_pos _)
    (hBlock M q ++ (List.replicate A (lBlock M q)).flatten ++ (List.replicate B (rBlock M q)).flatten)
    (M.sym σ).val
    (by
      show M.t + 2 + σ.val ≤ _
      rw [List.length_append, List.length_append, hBlock_length, blocks_length M q A _ (lBlock_length M q),
        blocks_length M q B _ (rBlock_length M q)]
      have h2 : M.t + 2 ≤ (M.t + 2) * A + (M.t + 2) * B := by
        rw [← Nat.mul_add]; exact Nat.le_mul_of_pos_right _ hAB
      omega)
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads.1] at hx
      obtain rfl := Option.some.inj hx
      show M.t + 2 ≤ _
      rw [hH, List.length_append, List.length_replicate, List.length_replicate]
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ hk2) (Nat.le_add_right _ _))
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads.1] at hx
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx
      rcases hx with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [hH]; simp
      · rw [hL]; simp
      · rw [hR]; simp)
  rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hout, hreads.2] at hg
  have hmod := Nat.mod_lt A (show 0 < M.t + 2 by omega)
  have hRs := pass_const (M.t + 2) (Phi.Rstar (M.Γ q σ) : Phi M.m (M.t + 2)) σ.val (by omega)
    (M.t + 2 - idx (M.Υ q σ))
  have hHo := pass_const_one (M.t + 2) (Phi.H (M.Γ q σ) : Phi M.m (M.t + 2)) σ.val (σ.val + 1) (by omega)
    (by omega)
  have hHoff : σ.val + (M.t + 2) - (σ.val + 1) = M.t + 1 := by omega
  rw [hHoff] at hHo
  have hsplit : List.replicate A (Phi.L (M.Γ q σ) : Phi M.m (M.t + 2))
      = List.replicate ((M.t + 2) * (A / (M.t + 2))) (Phi.L (M.Γ q σ))
        ++ List.replicate (A % (M.t + 2)) (Phi.L (M.Γ q σ)) := by
    rw [List.replicate_append_replicate, Nat.div_add_mod]
  have hLq := pass_const (M.t + 2) (Phi.L (M.Γ q σ) : Phi M.m (M.t + 2)) (M.t + 1) (by omega) (A / (M.t + 2))
  have hS := pass_skip (M.t + 2) (List.replicate (A % (M.t + 2)) (Phi.L (M.Γ q σ) : Phi M.m (M.t + 2)))
    (M.t + 1) (by rw [List.length_replicate]; omega)
  have hRq := pass_const (M.t + 2) (Phi.R (M.Γ q σ) : Phi M.m (M.t + 2)) (M.t + 1 - A % (M.t + 2)) (by omega)
    ((M.t + 2) * B)
  have hreads2 : passReads (M.t + 2) σ.val
        (List.replicate ((M.t + 2) * (M.t + 2 - idx (M.Υ q σ))) (Phi.Rstar (M.Γ q σ) : Phi M.m (M.t + 2))
          ++ List.replicate (σ.val + 1) (Phi.H (M.Γ q σ)) ++ List.replicate A (Phi.L (M.Γ q σ))
          ++ List.replicate ((M.t + 2) * ((M.t + 2) * B)) (Phi.R (M.Γ q σ)))
        = List.replicate (M.t + 2 - idx (M.Υ q σ)) (Phi.Rstar (M.Γ q σ)) ++ [Phi.H (M.Γ q σ)]
          ++ List.replicate (A / (M.t + 2)) (Phi.L (M.Γ q σ))
          ++ List.replicate ((M.t + 2) * B) (Phi.R (M.Γ q σ)) ∧
      passOffset (M.t + 2) σ.val
        (List.replicate ((M.t + 2) * (M.t + 2 - idx (M.Υ q σ))) (Phi.Rstar (M.Γ q σ) : Phi M.m (M.t + 2))
          ++ List.replicate (σ.val + 1) (Phi.H (M.Γ q σ)) ++ List.replicate A (Phi.L (M.Γ q σ))
          ++ List.replicate ((M.t + 2) * ((M.t + 2) * B)) (Phi.R (M.Γ q σ)))
        = M.t + 1 - A % (M.t + 2) := by
    rw [hsplit]
    simp only [passReads_append, passOffset_append, hRs.1, hRs.2, hHo.1, hHo.2, hLq.1, hLq.2, hS.1, hS.2,
      hRq.1, hRq.2, List.length_replicate, List.append_nil, and_self]
  have hflat : (List.replicate (M.t + 2 - idx (M.Υ q σ)) (Phi.Rstar (M.Γ q σ)) ++ [Phi.H (M.Γ q σ)]
          ++ List.replicate (A / (M.t + 2)) (Phi.L (M.Γ q σ))
          ++ List.replicate ((M.t + 2) * B) (Phi.R (M.Γ q σ))).flatMap (tagOfTM M cfg).rule
      = List.replicate ((M.t + 2) * (M.t + 2 - idx (M.Υ q σ))) (Phi.R (M.Γ q σ))
        ++ (hBlock M (M.Γ q σ) ++ (List.replicate (A / (M.t + 2)) (lBlock M (M.Γ q σ))).flatten
          ++ (List.replicate ((M.t + 2) * B) (rBlock M (M.Γ q σ))).flatten) := by
    have e1 : (tagOfTM M cfg).rule (.Rstar (M.Γ q σ)) = List.replicate (M.t + 2) (.R (M.Γ q σ)) := rfl
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_replicate,
      List.flatMap_replicate, List.flatMap_replicate, List.flatMap_singleton, e1,
      List.flatten_replicate_replicate, Nat.mul_comm (M.t + 2 - idx (M.Υ q σ))]
    simp only [List.append_assoc]
    rfl
  have hg2 := (tagOfTM M cfg).pass (Nat.succ_pos _)
    (List.replicate ((M.t + 2) * (M.t + 2 - idx (M.Υ q σ))) (Phi.Rstar (M.Γ q σ))
      ++ List.replicate (σ.val + 1) (Phi.H (M.Γ q σ)) ++ List.replicate A (Phi.L (M.Γ q σ))
      ++ List.replicate ((M.t + 2) * ((M.t + 2) * B)) (Phi.R (M.Γ q σ))) σ.val
    (by
      show M.t + 2 + σ.val ≤ _
      simp only [List.length_append, List.length_replicate]
      have h2 : M.t + 2 ≤ (M.t + 2) * (M.t + 2 - idx (M.Υ q σ)) := Nat.le_mul_of_pos_right _ hk2
      omega)
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads2.1] at hx
      have hm := List.mem_of_mem_head? hx
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hm
      show M.t + 2 ≤ (tagRule M cfg x).length
      rcases hm with ((⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩) | ⟨-, rfl⟩
      · exact Nat.le_of_eq (check_tagRule_Rstar_length M cfg _).symm
      · exact Nat.le_of_eq (check_tagRule_H_length M cfg _).symm
      · exact Nat.le_of_eq (check_tagRule_L_length M cfg _).symm
      · exact Nat.le_of_eq (check_tagRule_R_length M cfg _).symm)
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads2.1] at hx
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
      refine List.ne_nil_of_length_pos ?_
      show 0 < (tagRule M cfg x).length
      rcases hx with ((⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩) | ⟨-, rfl⟩
      · exact Nat.lt_of_lt_of_eq (Nat.succ_pos _) (check_tagRule_Rstar_length M cfg _).symm
      · exact Nat.lt_of_lt_of_eq (Nat.succ_pos _) (check_tagRule_H_length M cfg _).symm
      · exact Nat.lt_of_lt_of_eq (Nat.succ_pos _) (check_tagRule_L_length M cfg _).symm
      · exact Nat.lt_of_lt_of_eq (Nat.succ_pos _) (check_tagRule_R_length M cfg _).symm)
  rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads2.1, hreads2.2, hflat] at hg2
  have hg3 := r_pass M cfg (M.Γ q σ) (M.t + 1 - A % (M.t + 2)) (M.t + 2 - idx (M.Υ q σ))
    (hBlock M (M.Γ q σ) ++ (List.replicate (A / (M.t + 2)) (lBlock M (M.Γ q σ))).flatten
      ++ (List.replicate ((M.t + 2) * B) (rBlock M (M.Γ q σ))).flatten) (by omega)
    (by rw [List.length_append, List.length_append, hBlock_length]; omega)
  have hlast : (hBlock M (M.Γ q σ) ++ (List.replicate (A / (M.t + 2)) (lBlock M (M.Γ q σ))).flatten
        ++ (List.replicate ((M.t + 2) * B) (rBlock M (M.Γ q σ))).flatten
        ++ (List.replicate (M.t + 2 - idx (M.Υ q σ)) (rBlock M (M.Γ q σ))).flatten).drop (M.t + 1 - A % (M.t + 2))
      = canonTape M (M.Γ q σ) (M.popSym A) (A / (M.t + 2)) (M.pushNum B (M.Υ q σ)) := by
    rw [canonTape_eq]
    unfold TM.pushNum
    rw [← List.replicate_append_replicate, List.flatten_append]
    simp only [List.append_assoc]
    rfl
  rw [hlast] at hg3
  rw [canonTape_eq M q (M.sym σ) A B]
  refine ⟨_, ?_, (hg.trans hg2).trans hg3⟩
  rw [hreads.1, List.length_cons]
  omega


theorem run_leftEnd (M : TM) (cfg : TMConfig M) (q : Fin M.m) (c : Fin (M.t + 2)) (hc : c.val = M.t)
    (B : Nat) (hB : 0 < B) :
    ∃ n, (tagOfTM M cfg).Goes n (canonTape M q c 0 B) (canonTape M q (M.sym cfg.leftFirst) cfg.leftRest B) := by
  have ht := c.isLt
  have hk : symKind M.t c = .leftMarker := symKind_leftEnd c hc
  have haf := cfg.leftFirst.isLt
  have ha1 : cfg.aIdx.headD 1 = cfg.leftFirst.val + 1 := by
    exact headD_map_idx _ _
  have hN : (M.t + 2) ^ cfg.a.length + weightedSum (M.t + 2) (cfg.aIdx.drop 1) 1 = (M.t + 2) * cfg.leftRest := by
    have hlen : (cfg.a.reverse.drop 1).length + 1 = cfg.a.length := by
      have := List.length_pos_iff.mpr cfg.a_nonempty
      rw [List.length_drop, List.length_reverse]; omega
    unfold TMConfig.leftRest TMConfig.aIdx
    rw [number_weightedSum, hlen, Nat.mul_one, List.map_drop, Nat.add_comm]
  have hrest : 0 < cfg.leftRest := number_pos M _
  have hH : (tagOfTM M cfg).rule (.Hσ q c)
      = List.replicate (M.t + 1 + (M.t + 2) - (cfg.leftFirst.val + 1)) (.H q)
        ++ List.replicate ((M.t + 2) * cfg.leftRest) (.L q) := by
    simp only [tagOfTM, tagRule, hk, ha1, hN]
  have hR : (tagOfTM M cfg).rule (.Rσ q c) = List.replicate (M.t + 2) (.R q) := by
    simp only [tagOfTM, tagRule, hk]
  have hreads := canon_reads M q c 0 B
  rw [canonTape_eq M q c 0 B]
  have hout : (passReads (M.t + 2) c.val
        (hBlock M q ++ (List.replicate 0 (lBlock M q)).flatten ++ (List.replicate B (rBlock M q)).flatten)).flatMap
          (tagOfTM M cfg).rule
      = List.replicate (M.t + 1 + (M.t + 2) - (cfg.leftFirst.val + 1)) (.H q)
        ++ List.replicate ((M.t + 2) * cfg.leftRest) (.L q) ++ List.replicate ((M.t + 2) * B) (.R q) := by
    rw [hreads.1, List.replicate_zero, List.nil_append, List.flatMap_cons, List.flatMap_replicate, hH, hR,
      List.flatten_replicate_replicate, Nat.mul_comm B]
  have hg := (tagOfTM M cfg).pass (Nat.succ_pos _)
    (hBlock M q ++ (List.replicate 0 (lBlock M q)).flatten ++ (List.replicate B (rBlock M q)).flatten) c.val
    (by
      show M.t + 2 + c.val ≤ _
      rw [List.length_append, List.length_append, hBlock_length, blocks_length M q 0 _ (lBlock_length M q),
        blocks_length M q B _ (rBlock_length M q)]
      have h2 : M.t + 2 ≤ (M.t + 2) * B := Nat.le_mul_of_pos_right _ hB
      omega)
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads.1] at hx
      obtain rfl := Option.some.inj hx
      show M.t + 2 ≤ _
      rw [hH, List.length_append, List.length_replicate, List.length_replicate]
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ hrest) (Nat.le_add_left _ _))
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads.1] at hx
      simp only [List.replicate_zero, List.nil_append, List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨-, rfl⟩
      · rw [hH]
        refine List.ne_nil_of_length_pos ?_
        rw [List.length_append, List.length_replicate, List.length_replicate]
        omega
      · rw [hR]; simp)
  rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hout, hreads.2] at hg
  obtain ⟨m, -, hm⟩ := plain_pass M cfg q c.val (M.t + 1 + (M.t + 2) - (cfg.leftFirst.val + 1)) cfg.leftRest
    ((M.t + 2) * B) (M.sym cfg.leftFirst) ht (by omega) (by omega) hrest (by rw [Nat.mul_mod_right]; omega)
    (by rw [Nat.mul_mod_right]; show cfg.leftFirst.val = _; omega)
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _)] at hm
  exact ⟨_, hg.trans hm⟩


theorem run_rightEnd (M : TM) (cfg : TMConfig M) (q : Fin M.m) (c : Fin (M.t + 2)) (hc : c.val = M.t + 1)
    (A : Nat) (hA : 0 < A) :
    ∃ n, (tagOfTM M cfg).Goes n (canonTape M q c A 0) (canonTape M q (M.sym cfg.rightFirst) A cfg.rightRest) := by
  have ht := c.isLt
  have hk : symKind M.t c = .rightMarker := symKind_rightEnd c hc
  have hef := cfg.rightFirst.isLt
  have he1 : cfg.eIdx.headD 1 = cfg.rightFirst.val + 1 := by
    exact headD_map_idx _ _
  have hE : weightedSum (M.t + 2) (cfg.eIdx.drop 1) 1 = (M.t + 2) * cfg.rightRest := by
    unfold TMConfig.rightRest TMConfig.eIdx
    rw [number_weightedSum, Nat.mul_zero, List.map_drop]; rfl
  have hH : (tagOfTM M cfg).rule (.Hσ q c)
      = List.replicate ((M.t + 2) * cfg.rightRest) (.Rstar q)
        ++ List.replicate (M.t + 2 + (M.t + 2) - (cfg.rightFirst.val + 1)) (.H q) := by
    simp only [tagOfTM, tagRule, hk, he1, hE]
  have hL : (tagOfTM M cfg).rule (.Lσ q c) = List.replicate (M.t + 2) (.L q) := by
    simp only [tagOfTM, tagRule, hk]
  have hreads := canon_reads M q c A 0
  rw [canonTape_eq M q c A 0]
  have hout : (passReads (M.t + 2) c.val
        (hBlock M q ++ (List.replicate A (lBlock M q)).flatten ++ (List.replicate 0 (rBlock M q)).flatten)).flatMap
          (tagOfTM M cfg).rule
      = List.replicate ((M.t + 2) * cfg.rightRest) (.Rstar q)
        ++ List.replicate (M.t + 2 + (M.t + 2) - (cfg.rightFirst.val + 1)) (.H q)
        ++ List.replicate ((M.t + 2) * A) (.L q) := by
    rw [hreads.1, List.replicate_zero, List.append_nil, List.flatMap_cons, List.flatMap_replicate, hH, hL,
      List.flatten_replicate_replicate, Nat.mul_comm A]
  have hsA : M.t + 2 ≤ (M.t + 2) * A := Nat.le_mul_of_pos_right _ hA
  have hg := (tagOfTM M cfg).pass (Nat.succ_pos _)
    (hBlock M q ++ (List.replicate A (lBlock M q)).flatten ++ (List.replicate 0 (rBlock M q)).flatten) c.val
    (by
      show M.t + 2 + c.val ≤ _
      rw [List.length_append, List.length_append, hBlock_length, blocks_length M q A _ (lBlock_length M q),
        blocks_length M q 0 _ (rBlock_length M q)]
      omega)
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads.1] at hx
      obtain rfl := Option.some.inj hx
      show M.t + 2 ≤ _
      rw [hH, List.length_append, List.length_replicate, List.length_replicate]
      omega)
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads.1] at hx
      simp only [List.replicate_zero, List.append_nil, List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨-, rfl⟩
      · rw [hH]
        refine List.ne_nil_of_length_pos ?_
        rw [List.length_append, List.length_replicate, List.length_replicate]
        omega
      · rw [hL]; simp)
  rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hout, hreads.2] at hg
  have hRs := pass_const (M.t + 2) (Phi.Rstar q : Phi M.m (M.t + 2)) c.val ht cfg.rightRest
  have hHo := pass_const_one (M.t + 2) (Phi.H q : Phi M.m (M.t + 2)) c.val
    (M.t + 2 + (M.t + 2) - (cfg.rightFirst.val + 1)) (by omega) (by omega)
  have hHoff : c.val + (M.t + 2) - (M.t + 2 + (M.t + 2) - (cfg.rightFirst.val + 1)) = cfg.rightFirst.val := by
    omega
  rw [hHoff] at hHo
  have hLq := pass_const (M.t + 2) (Phi.L q : Phi M.m (M.t + 2)) cfg.rightFirst.val (by omega) A
  have hreads2 : passReads (M.t + 2) c.val
        (List.replicate ((M.t + 2) * cfg.rightRest) (Phi.Rstar q : Phi M.m (M.t + 2))
          ++ List.replicate (M.t + 2 + (M.t + 2) - (cfg.rightFirst.val + 1)) (Phi.H q)
          ++ List.replicate ((M.t + 2) * A) (Phi.L q))
        = List.replicate cfg.rightRest (Phi.Rstar q) ++ [Phi.H q] ++ List.replicate A (Phi.L q) ∧
      passOffset (M.t + 2) c.val
        (List.replicate ((M.t + 2) * cfg.rightRest) (Phi.Rstar q : Phi M.m (M.t + 2))
          ++ List.replicate (M.t + 2 + (M.t + 2) - (cfg.rightFirst.val + 1)) (Phi.H q)
          ++ List.replicate ((M.t + 2) * A) (Phi.L q))
        = cfg.rightFirst.val := by
    simp only [passReads_append, passOffset_append, hRs.1, hRs.2, hHo.1, hHo.2, hLq.1, hLq.2, and_self]
  have hflat : (List.replicate cfg.rightRest (Phi.Rstar q) ++ [Phi.H q] ++ List.replicate A (Phi.L q)).flatMap
          (tagOfTM M cfg).rule
      = List.replicate ((M.t + 2) * cfg.rightRest) (Phi.R q)
        ++ (hBlock M q ++ (List.replicate A (lBlock M q)).flatten) := by
    have e1 : (tagOfTM M cfg).rule (.Rstar q) = List.replicate (M.t + 2) (.R q) := rfl
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_replicate, List.flatMap_replicate,
      List.flatMap_singleton, e1, List.flatten_replicate_replicate, Nat.mul_comm cfg.rightRest,
      List.append_assoc]
    rfl
  have hg2 := (tagOfTM M cfg).pass (Nat.succ_pos _)
    (List.replicate ((M.t + 2) * cfg.rightRest) (Phi.Rstar q)
      ++ List.replicate (M.t + 2 + (M.t + 2) - (cfg.rightFirst.val + 1)) (Phi.H q)
      ++ List.replicate ((M.t + 2) * A) (Phi.L q)) c.val
    (by
      show M.t + 2 + c.val ≤ _
      simp only [List.length_append, List.length_replicate]
      omega)
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads2.1] at hx
      have hm := List.mem_of_mem_head? hx
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hm
      show M.t + 2 ≤ (tagRule M cfg x).length
      rcases hm with (⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩
      · exact Nat.le_of_eq (check_tagRule_Rstar_length M cfg _).symm
      · exact Nat.le_of_eq (check_tagRule_H_length M cfg _).symm
      · exact Nat.le_of_eq (check_tagRule_L_length M cfg _).symm)
    (by
      intro x hx
      rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads2.1] at hx
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
      refine List.ne_nil_of_length_pos ?_
      show 0 < (tagRule M cfg x).length
      rcases hx with (⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩
      · exact Nat.lt_of_lt_of_eq (Nat.succ_pos _) (check_tagRule_Rstar_length M cfg _).symm
      · exact Nat.lt_of_lt_of_eq (Nat.succ_pos _) (check_tagRule_H_length M cfg _).symm
      · exact Nat.lt_of_lt_of_eq (Nat.succ_pos _) (check_tagRule_L_length M cfg _).symm)
  rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, hreads2.1, hreads2.2, hflat] at hg2
  have hg3 := r_pass M cfg q cfg.rightFirst.val cfg.rightRest
    (hBlock M q ++ (List.replicate A (lBlock M q)).flatten) (by omega)
    (by rw [List.length_append, hBlock_length]; omega)
  have hlast : (hBlock M q ++ (List.replicate A (lBlock M q)).flatten
        ++ (List.replicate cfg.rightRest (rBlock M q)).flatten).drop cfg.rightFirst.val
      = canonTape M q (M.sym cfg.rightFirst) A cfg.rightRest := by
    rw [canonTape_eq]
    rfl
  rw [hlast] at hg3
  exact ⟨_, (hg.trans hg2).trans hg3⟩


theorem halt_reads_empty (M : TM) (cfg : TMConfig M) (q : Fin M.m) (σ : Fin M.t) (A B : Nat)
    (hd : M.Δ q σ = .halt) :
    ∀ k u x xs, (tagOfTM M cfg).run k (canonTape M q (M.sym σ) A B) = some u → u = x :: xs →
      (tagOfTM M cfg).rule x = [] := by
  rw [canonTape_eq]
  refine (tagOfTM M cfg).pass_halt _ _ ?_
  intro x hx
  rw [show (tagOfTM M cfg).deletion = M.t + 2 from rfl, (canon_reads M q (M.sym σ) A B).1] at hx
  have hσ : (M.sym σ).val < M.t := σ.isLt
  have hd' : M.Δ q ⟨(M.sym σ).val, hσ⟩ = .halt := hd
  simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx
  rcases hx with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact check_tagRule_Hsigma_halt M cfg q _ hσ hd'
  · exact check_tagRule_Lsigma_halt M cfg q _ hσ hd'
  · exact check_tagRule_Rsigma_halt M cfg q _ hσ hd'


theorem tapeStream_cons_zero {α : Type} (x : α) (near per : List α) (h : per ≠ []) :
    tapeStream (x :: near) per h 0 = x := rfl

theorem tapeStream_cons_succ {α : Type} (x : α) (near per : List α) (h : per ≠ []) (k : Nat) :
    tapeStream (x :: near) per h (k + 1) = tapeStream near per h k := by
  simp [tapeStream]

theorem tapeStream_nil_zero {α : Type} (per : List α) (h : per ≠ []) : tapeStream [] per h 0 = per.head h := by
  simp [tapeStream, List.head_eq_getElem]

theorem tapeStream_nil_succ {α : Type} (per : List α) (h : per ≠ []) (k : Nat) :
    tapeStream [] per h (k + 1) = tapeStream (per.drop 1) per h k := by
  simp only [tapeStream, List.getElem?_nil, Option.getD_none, List.length_nil, Nat.sub_zero, List.getElem?_drop,
    List.length_drop]
  by_cases hk : k + 1 < per.length
  · rw [List.getElem?_eq_getElem (show 1 + k < per.length by omega), Option.getD_some]
    simp only [Nat.mod_eq_of_lt hk, Nat.add_comm]
  · rw [List.getElem?_eq_none (show per.length ≤ 1 + k by omega), Option.getD_none]
    congr 1
    have := List.length_pos_iff.mpr h
    rw [Nat.mod_eq_sub_mod (by omega)]
    congr 1
    omega

theorem number_cons_mod (M : TM) (σ : Fin M.t) (l : List (Fin M.t)) (top : Nat) :
    M.number (σ :: l) top % (M.t + 2) = M.t + 2 - idx σ := by
  show ((M.t + 2) * M.number l top + (M.t + 2 - idx σ)) % (M.t + 2) = _
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold idx; omega)]

theorem number_cons_div (M : TM) (σ : Fin M.t) (l : List (Fin M.t)) (top : Nat) :
    M.number (σ :: l) top / (M.t + 2) = M.number l top := by
  show ((M.t + 2) * M.number l top + (M.t + 2 - idx σ)) / (M.t + 2) = _
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by unfold idx; omega), Nat.add_zero]

theorem represents_initial (M : TM) (cfg : TMConfig M) :
    Represents M cfg cfg.γ (M.sym cfg.c) (M.number cfg.b.reverse 1) (M.number cfg.d 0) (cfg.γ, 0, cfg.cell) := by
  refine ⟨rfl, cfg.b.reverse, cfg.d, fun k => ?_, fun k => ?_, Or.inl ⟨?_, rfl, rfl⟩⟩
  · show cfg.cell (0 - 1 - (k : Int)) = _
    have hk : (-(0 - 1 - (k : Int))).toNat - 1 = k := by omega
    simp only [TMConfig.cell]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [hk, tapeStream]
    by_cases h : k < cfg.b.length
    · rw [ite_eq_left h, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show k < cfg.b.reverse.length by simpa using h)]
      rfl
    · have hp : (k - cfg.b.length) % cfg.a.length < cfg.a.reverse.length := by
        rw [List.length_reverse]; exact Nat.mod_lt _ (List.length_pos_iff.mpr cfg.a_nonempty)
      rw [ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
        List.getElem?_eq_none (show cfg.b.reverse.length ≤ k by simpa using h)]
      simp only [Option.getD_some, Option.getD_none, List.length_reverse]
  · show cfg.cell (0 + 1 + (k : Int)) = _
    have hk : (0 + 1 + (k : Int)).toNat - 1 = k := by omega
    simp only [TMConfig.cell]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [hk, tapeStream]
    by_cases h : k < cfg.d.length
    · rw [ite_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      rfl
    · have hp : (k - cfg.d.length) % cfg.e.length < cfg.e.length :=
        Nat.mod_lt _ (List.length_pos_iff.mpr cfg.e_nonempty)
      rw [ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
        List.getElem?_eq_none (show cfg.d.length ≤ k by omega)]
      simp only [Option.getD_some, Option.getD_none]
  · show M.sym cfg.c = M.sym (cfg.cell 0)
    simp [TMConfig.cell]

theorem represents_right (M : TM) (cfg : TMConfig M) (q : Fin M.m) (σ : Fin M.t) (A B : Nat)
    (st : Fin M.m × Int × (Int → Fin M.t)) (h : Represents M cfg q (M.sym σ) A B st) :
    Represents M cfg (M.Γ q σ) (M.popSym B) (M.pushNum A (M.Υ q σ)) (B / (M.t + 2))
      (M.Γ q σ, st.2.1 + 1, fun i => if i = st.2.1 then M.Υ q σ else st.2.2 i) := by
  obtain ⟨q0, p, tape⟩ := st
  obtain ⟨-, left, right, hl, hr, hcase⟩ := h
  simp only at hl hr hcase ⊢
  have hσ := σ.isLt
  rcases hcase with ⟨-, hA, hB⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
  rotate_left
  · simp only [TM.sym] at hc; omega
  · simp only [TM.sym] at hc; omega
  have hleft : ∀ k : Nat, (if p + 1 - 1 - (k : Int) = p then M.Υ q σ else tape (p + 1 - 1 - (k : Int)))
      = tapeStream (M.Υ q σ :: left) cfg.a.reverse (by simpa using cfg.a_nonempty) k := by
    intro k
    cases k with
    | zero => rw [ite_eq_left (by omega), tapeStream_cons_zero]
    | succ k =>
      rw [ite_eq_right (by omega), tapeStream_cons_succ, ← hl k]
      congr 1; omega
  cases right with
  | cons r rs =>
    have hr' := r.isLt
    refine ⟨rfl, M.Υ q σ :: left, rs, hleft, fun k => ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
    · show (if p + 1 + 1 + (k : Int) = p then M.Υ q σ else tape (p + 1 + 1 + (k : Int))) = _
      have h1 := hr (k + 1)
      rw [tapeStream_cons_succ] at h1
      rw [ite_eq_right (by omega), ← h1]
      congr 1; omega
    · show M.popSym B = M.sym (if p + 1 = p then M.Υ q σ else tape (p + 1))
      have h0 := hr 0
      rw [tapeStream_cons_zero, show p + 1 + ((0 : Nat) : Int) = p + 1 by omega] at h0
      rw [ite_eq_right (by omega), h0]
      apply Fin.ext
      show M.t + 1 - B % (M.t + 2) = r.val
      rw [hB, number_cons_mod]; unfold idx; omega
    · rw [hA]; rfl
    · rw [hB, number_cons_div]
  | nil =>
    have hB0 : B = 0 := hB
    subst hB0
    refine ⟨rfl, M.Υ q σ :: left, cfg.e.drop 1, hleft, fun k => ?_, Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, rfl⟩)⟩
    · show (if p + 1 + 1 + (k : Int) = p then M.Υ q σ else tape (p + 1 + 1 + (k : Int))) = _
      have h1 := hr (k + 1)
      rw [tapeStream_nil_succ] at h1
      rw [ite_eq_right (by omega), ← h1]
      congr 1; omega
    · show M.t + 1 - 0 % (M.t + 2) = M.t + 1
      simp
    · exact Nat.zero_div _
    · show (if p + 1 = p then M.Υ q σ else tape (p + 1)) = cfg.rightFirst
      have h0 := hr 0
      rw [tapeStream_nil_zero, show p + 1 + ((0 : Nat) : Int) = p + 1 by omega] at h0
      rw [ite_eq_right (by omega), h0]; rfl
    · rw [hA]; rfl

theorem represents_left (M : TM) (cfg : TMConfig M) (q : Fin M.m) (σ : Fin M.t) (A B : Nat)
    (st : Fin M.m × Int × (Int → Fin M.t)) (h : Represents M cfg q (M.sym σ) A B st) :
    Represents M cfg (M.Γ q σ) (M.popSym A) (A / (M.t + 2)) (M.pushNum B (M.Υ q σ))
      (M.Γ q σ, st.2.1 - 1, fun i => if i = st.2.1 then M.Υ q σ else st.2.2 i) := by
  obtain ⟨q0, p, tape⟩ := st
  obtain ⟨-, left, right, hl, hr, hcase⟩ := h
  simp only at hl hr hcase ⊢
  have hσ := σ.isLt
  rcases hcase with ⟨-, hA, hB⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
  rotate_left
  · simp only [TM.sym] at hc; omega
  · simp only [TM.sym] at hc; omega
  have hright : ∀ k : Nat, (if p - 1 + 1 + (k : Int) = p then M.Υ q σ else tape (p - 1 + 1 + (k : Int)))
      = tapeStream (M.Υ q σ :: right) cfg.e cfg.e_nonempty k := by
    intro k
    cases k with
    | zero => rw [ite_eq_left (by omega), tapeStream_cons_zero]
    | succ k =>
      rw [ite_eq_right (by omega), tapeStream_cons_succ, ← hr k]
      congr 1; omega
  cases left with
  | cons l ls =>
    have hl' := l.isLt
    refine ⟨rfl, ls, M.Υ q σ :: right, fun k => ?_, hright, Or.inl ⟨?_, ?_, ?_⟩⟩
    · show (if p - 1 - 1 - (k : Int) = p then M.Υ q σ else tape (p - 1 - 1 - (k : Int))) = _
      have h1 := hl (k + 1)
      rw [tapeStream_cons_succ] at h1
      rw [ite_eq_right (by omega), ← h1]
      congr 1; omega
    · show M.popSym A = M.sym (if p - 1 = p then M.Υ q σ else tape (p - 1))
      have h0 := hl 0
      rw [tapeStream_cons_zero, show p - 1 - ((0 : Nat) : Int) = p - 1 by omega] at h0
      rw [ite_eq_right (by omega), h0]
      apply Fin.ext
      show M.t + 1 - A % (M.t + 2) = l.val
      rw [hA, number_cons_mod]; unfold idx; omega
    · rw [hA, number_cons_div]
    · rw [hB]; rfl
  | nil =>
    have hA1 : A = 1 := hA
    subst hA1
    refine ⟨rfl, cfg.a.reverse.drop 1, M.Υ q σ :: right, fun k => ?_, hright,
      Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, rfl, ?_⟩)⟩
    · show (if p - 1 - 1 - (k : Int) = p then M.Υ q σ else tape (p - 1 - 1 - (k : Int))) = _
      have h1 := hl (k + 1)
      rw [tapeStream_nil_succ] at h1
      rw [ite_eq_right (by omega), ← h1]
      congr 1; omega
    · show M.t + 1 - 1 % (M.t + 2) = M.t
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · exact Nat.div_eq_of_lt (by omega)
    · have := (M.Υ q σ).isLt
      unfold TM.pushNum idx; omega
    · show (if p - 1 = p then M.Υ q σ else tape (p - 1)) = cfg.leftFirst
      have h0 := hl 0
      rw [tapeStream_nil_zero, show p - 1 - ((0 : Nat) : Int) = p - 1 by omega] at h0
      rw [ite_eq_right (by omega), h0]; rfl
    · rw [hB]; rfl

theorem settle (M : TM) (cfg : TMConfig M) (q : Fin M.m) (c : Fin (M.t + 2)) (A B : Nat)
    (st : Fin M.m × Int × (Int → Fin M.t)) (h : Represents M cfg q c A B st) :
    ∃ n σ A' B', (tagOfTM M cfg).Goes n (canonTape M q c A B) (canonTape M q (M.sym σ) A' B') ∧
      Represents M cfg q (M.sym σ) A' B' st := by
  have h' := h
  obtain ⟨hq, left, right, hl, hr, hcase⟩ := h
  rcases hcase with ⟨hc, -, -⟩ | ⟨hc, hA, hB0, hh, hleft, hB⟩ | ⟨hc, hB, hh, hA, hright⟩
  · subst hc
    exact ⟨0, _, A, B, ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, h'⟩
  · subst hA
    obtain ⟨n, hn⟩ := run_leftEnd M cfg q c hc B hB0
    refine ⟨n, cfg.leftFirst, cfg.leftRest, B, hn, hq, left, right, hl, hr, Or.inl ⟨?_, ?_, hB⟩⟩
    · rw [hh]
    · rw [hleft]; rfl
  · subst hB
    obtain ⟨n, hn⟩ := run_rightEnd M cfg q c hc A (by rw [hA]; exact number_pos M left)
    refine ⟨n, cfg.rightFirst, A, cfg.rightRest, hn, hq, left, right, hl, hr, Or.inl ⟨?_, hA, ?_⟩⟩
    · rw [hh]
    · rw [hright]; rfl

theorem represents_head (M : TM) (cfg : TMConfig M) (q : Fin M.m) (σ : Fin M.t) (A B : Nat)
    (st : Fin M.m × Int × (Int → Fin M.t)) (h : Represents M cfg q (M.sym σ) A B st) :
    q = st.1 ∧ st.2.2 st.2.1 = σ ∧ 0 < A + B := by
  obtain ⟨hq, left, right, -, -, hcase⟩ := h
  have hσ := σ.isLt
  rcases hcase with ⟨hc, hA, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
  · have hv := congrArg Fin.val hc
    simp only [TM.sym] at hv
    have := number_pos M left
    exact ⟨hq, Fin.ext hv.symm, by omega⟩
  · simp only [TM.sym] at hc; omega
  · simp only [TM.sym] at hc; omega

theorem represents_step (M : TM) (cfg : TMConfig M) (q : Fin M.m) (σ : Fin M.t) (A B : Nat)
    (st st' : Fin M.m × Int × (Int → Fin M.t)) (h : Represents M cfg q (M.sym σ) A B st)
    (hs : M.step st = some st') :
    ∃ n q' c A' B', 0 < n ∧ (tagOfTM M cfg).Goes n (canonTape M q (M.sym σ) A B) (canonTape M q' c A' B') ∧
      Represents M cfg q' c A' B' st' := by
  obtain ⟨hq, hg, hAB⟩ := represents_head M cfg q σ A B st h
  have hR := represents_right M cfg q σ A B st h
  have hL := represents_left M cfg q σ A B st h
  obtain ⟨q0, p, tape⟩ := st
  simp only at hq hg hR hL
  rw [← hq] at hs
  simp only [TM.step, hg] at hs
  cases hd : M.Δ q σ with
  | halt => rw [hd] at hs; cases hs
  | right =>
    rw [hd] at hs
    obtain rfl := Option.some.inj hs
    obtain ⟨n, hn, hgo⟩ := run_right M cfg q σ A B hd hAB
    exact ⟨n, _, _, _, _, hn, hgo, hR⟩
  | left =>
    rw [hd] at hs
    obtain rfl := Option.some.inj hs
    obtain ⟨n, hn, hgo⟩ := run_left M cfg q σ A B hd hAB
    exact ⟨n, _, _, _, _, hn, hgo, hL⟩

theorem tag_follows_machine (M : TM) (cfg : TMConfig M) :
    ∀ (n : Nat) (st : Fin M.m × Int × (Int → Fin M.t)), M.run n (cfg.γ, 0, cfg.cell) = some st →
      ∃ k q σ A B, n ≤ k ∧ (tagOfTM M cfg).Goes k (tagTape M cfg) (canonTape M q (M.sym σ) A B) ∧
        Represents M cfg q (M.sym σ) A B st
  | 0, st, h => by
    obtain rfl := Option.some.inj h
    obtain ⟨k, hk⟩ := run_initial M cfg
    exact ⟨k, _, _, _, _, Nat.zero_le _, hk, represents_initial M cfg⟩
  | n + 1, st, h => by
    simp only [TM.run] at h
    cases hr : M.run n (cfg.γ, 0, cfg.cell) with
    | none => rw [hr] at h; cases h
    | some st0 =>
      rw [hr, Option.bind_some] at h
      obtain ⟨k, q, σ, A, B, hk, hgo, hrep⟩ := tag_follows_machine M cfg n st0 hr
      obtain ⟨m, q', c, A', B', hm, hgo', hrep'⟩ := represents_step M cfg q σ A B st0 st hrep h
      obtain ⟨l, σ', A'', B'', hgo'', hrep''⟩ := settle M cfg q' c A' B' st hrep'
      exact ⟨k + m + l, q', σ', A'', B'', by omega, (hgo.trans hgo').trans hgo'', hrep''⟩

theorem halting_ends_appendants (M : TM) (cfg : TMConfig M) :
    cfg.Halts → (tagOfTM M cfg).NoMoreAppendants (tagTape M cfg) := by
  rintro ⟨n, st, hr, hs⟩
  obtain ⟨k, q, σ, A, B, -, hgo, hrep⟩ := tag_follows_machine M cfg n st hr
  obtain ⟨hq, hg, -⟩ := represents_head M cfg q σ A B st hrep
  have hd : M.Δ q σ = .halt := by
    obtain ⟨q0, p, tape⟩ := st
    simp only at hq hg
    rw [← hq] at hs
    simp only [TM.step, hg] at hs
    cases hd : M.Δ q σ with
    | halt => rfl
    | left => rw [hd] at hs; cases hs
    | right => rw [hd] at hs; cases hs
  refine ⟨k, _, hgo.run, fun j u x xs hj hu he => ?_⟩
  refine halt_reads_empty M cfg q σ A B hd (j - k) u x xs ?_ he
  rw [← (tagOfTM M cfg).run_add hgo.run, Nat.add_sub_cancel' hj]
  exact hu

theorem live_while_running (M : TM) (cfg : TMConfig M) (h : ¬ cfg.Halts) (j : Nat) :
    (tagOfTM M cfg).Live (tagTape M cfg) j := by
  have hrun : ∀ n, ∃ st, M.run n (cfg.γ, 0, cfg.cell) = some st := by
    intro n
    induction n with
    | zero => exact ⟨_, rfl⟩
    | succ n ih =>
      obtain ⟨st, hst⟩ := ih
      cases hs : M.step st with
      | none => exact absurd ⟨n, st, hst, hs⟩ h
      | some st' => exact ⟨st', by simp only [TM.run, hst, Option.bind_some, hs]⟩
  obtain ⟨st, hst⟩ := hrun (j + 1)
  obtain ⟨k, q, σ, A, B, hk, hgo, -⟩ := tag_follows_machine M cfg (j + 1) st hst
  exact hgo.live j (by omega)

theorem tag_runs_while_machine_runs (M : TM) (cfg : TMConfig M) :
    (tagOfTM M cfg).HaltsFrom (tagTape M cfg) → cfg.Halts := by
  rintro ⟨n, hn⟩
  refine Classical.byContradiction fun h => ?_
  obtain ⟨x, xs, hr, -⟩ := live_while_running M cfg h n
  rw [hn] at hr
  cases hr

theorem tm_to_cyclic (M : TM) (cfg : TMConfig M) :
    cfg.Halts ↔ (cyclicOfTM M cfg).Exhausts (cyclicTapeOfTM M cfg) :=
  ⟨fun h => exhausts_of_noMore M cfg (halting_ends_appendants M cfg h),
    fun h => tag_runs_while_machine_runs M cfg (tag_halts_of_exhausts M cfg h)⟩

end Rule110
