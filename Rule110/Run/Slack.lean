import Rule110.Run.Trace
import Rule110.Encode.VerticalHeight

namespace Rule110

namespace Slack

def total (f : Nat → Int) : Nat → Nat → Int
  | _, 0 => 0
  | a, n + 1 => f a + total f (a + 1) n

theorem total_add (f : Nat → Int) (a n m : Nat) : total f a (n + m) = total f a n + total f (a + n) m := by
  induction n generalizing a with
  | zero => simp [total]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [total]
    rw [ih, show a + 1 + n = a + (n + 1) by omega]
    omega

theorem total_nonneg (f : Nat → Int) (h : ∀ i, 0 ≤ f i) (a n : Nat) : 0 ≤ total f a n := by
  induction n generalizing a with
  | zero => simp [total]
  | succ n ih =>
    have x := h a
    have y := ih (a + 1)
    simp only [total]
    omega

theorem total_const (f : Nat → Int) (v : Int) (a n : Nat) (h : ∀ i, i < n → f (a + i) = v) :
    total f a n = (n : Int) * v := by
  induction n generalizing a with
  | zero => simp [total]
  | succ n ih =>
    have x : f a = v := by simpa using h 0 (by omega)
    have y := ih (a + 1) (fun i hi => by
      rw [show a + 1 + i = a + (i + 1) by omega]
      exact h _ (by omega))
    simp only [total]
    rw [x, y]
    push_cast
    rw [Int.add_mul]
    omega

theorem total_plus (f : Nat → Int) (K : Int) (a n : Nat) :
    total (fun i => f i + K) a n = total f a n + (n : Int) * K := by
  induction n generalizing a with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    rw [ih]
    push_cast
    rw [Int.add_mul]
    omega

theorem total_periodic (f : Nat → Int) (L : Nat) (h : ∀ i, f (i + L) = f i) (q a n : Nat) :
    total f (q * L + a) n = total f a n := by
  have one : ∀ n a, total f (a + L) n = total f a n := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      simp only [total]
      rw [h, show a + L + 1 = a + 1 + L by omega, ih]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * L + a = q * L + a + L by rw [Nat.add_mul]; omega, one, ih]

theorem total_list {α : Type} (g : α → Int) (d : α) : ∀ (l : List α) (f : Nat → Int),
    (∀ i, i < l.length → f i = g (l.getD i d)) → total f 0 l.length = (l.map g).sum
  | [], _, _ => rfl
  | x :: l, f, h => by
    have shift : ∀ n a, total f (a + 1) n = total (fun i => f (i + 1)) a n := by
      intro n
      induction n with
      | zero => intro a; rfl
      | succ n ih =>
        intro a
        simp only [total]
        rw [ih]
    have head : f 0 = g x := h 0 (by simp)
    have rest := total_list g d l (fun i => f (i + 1)) (fun i hi => h (i + 1) (by simpa using hi))
    simp only [List.length_cons, total, List.map_cons, List.sum_cons]
    rw [head, shift, rest]

theorem sum_flat {α β : Type} (g : α → List β) (s : β → Int) :
    ∀ l : List α, ((l.flatMap g).map s).sum = (l.map fun x => ((g x).map s).sum).sum
  | [] => rfl
  | x :: l => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append_int, List.map_cons, List.sum_cons]
    rw [sum_flat g s l]

def height (C : CyclicTagSystem) (s : Block → Int) (i : Nat) : Int :=
  ((appendantBlocks (C.appendants.getD (i % C.appendants.length) [])).map s).sum

def last (C : CyclicTagSystem) (P : Nat) (c : Progress) : Nat :=
  if c.last < 0 then P else (c.last.toNat / C.appendants.length + 1) * C.appendants.length + P

def R (C : CyclicTagSystem) (P : Nat) (s : Block → Int) (K margin slack : Int) (c : Progress) : Prop :=
  margin + total (fun i => height C s i + K) c.step (last C P c - c.step) ≤ slack

def SlackStep (C : CyclicTagSystem) (s : Block → Int) (V K g slack slack' : Int) (c : Progress) : Prop :=
  if C.appends c then V - g ≤ slack' else slack - height C s c.step - K ≤ slack'

structure Bounds (C : CyclicTagSystem) (P : Nat) (s : Block → Int) (V K g margin : Int) : Prop where
  short : P ≤ C.appendants.length
  pos : 0 < C.appendants.length
  empty : ∀ i, P ≤ i → i < C.appendants.length → C.appendants.getD i [] = []
  nonneg : ∀ b, 0 ≤ s b
  cost : 0 ≤ K
  twice : 2 * ((C.appendants.flatMap appendantBlocks).map s).sum ≤ V
  room : margin + g + ((C.appendants.length + P : Nat) : Int) * K ≤ ((C.appendants.length - P : Nat) : Int) * s .L

def AppendsIn (C : CyclicTagSystem) (P : Nat) (tape : List Sym) (j : Nat) : Prop :=
  ∃ m, j * C.appendants.length ≤ m ∧ m < j * C.appendants.length + P ∧
    ∃ d, C.trace tape m = some d ∧ C.appends d = true

def pass (C : CyclicTagSystem) (c : Progress) : Nat :=
  if c.last < 0 then 0 else c.last.toNat / C.appendants.length + 1

section

variable {C : CyclicTagSystem} {P : Nat} {s : Block → Int} {V K g margin : Int}

theorem height_nonneg (b : Bounds C P s V K g margin) (i : Nat) : 0 ≤ height C s i := by
  have all : ∀ l : List Block, 0 ≤ (l.map s).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      have := b.nonneg x
      simp only [List.map_cons, List.sum_cons]
      omega
  exact all _

theorem height_periodic (i : Nat) : height C s (i + C.appendants.length) = height C s i := by
  unfold height
  rw [Nat.add_mod_right]

theorem pass_total (_b : Bounds C P s V K g margin) (q : Nat) :
    total (height C s) (q * C.appendants.length) C.appendants.length =
      ((C.appendants.flatMap appendantBlocks).map s).sum := by
  have p := total_periodic (height C s) C.appendants.length height_periodic q 0 C.appendants.length
  rw [Nat.add_zero] at p
  rw [p, sum_flat]
  refine total_list (fun x => ((appendantBlocks x).map s).sum) [] C.appendants _ (fun i hi => ?_)
  unfold height
  rw [Nat.mod_eq_of_lt hi]

theorem tail_total (b : Bounds C P s V K g margin) (q : Nat) :
    total (height C s) (q * C.appendants.length + P) (C.appendants.length - P) =
      ((C.appendants.length - P : Nat) : Int) * s .L := by
  refine total_const _ _ _ _ (fun i hi => ?_)
  unfold height
  have lt : P + i < C.appendants.length := by omega
  rw [show q * C.appendants.length + P + i = P + i + q * C.appendants.length by omega, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt lt, b.empty _ (by omega) lt]
  show s .L + 0 = s .L
  omega

theorem window (b : Bounds C P s V K g margin) (q p : Nat) (hp : p ≤ C.appendants.length) :
    total (fun i => height C s i + K) (q * C.appendants.length + p)
        ((q + 1) * C.appendants.length + P - (q * C.appendants.length + p)) ≤ V - g - margin := by
  have hn := height_nonneg b
  have eq1 : (q + 1) * C.appendants.length = q * C.appendants.length + C.appendants.length := by
    rw [Nat.add_mul, Nat.one_mul]
  have short := b.short
  have len : (q + 1) * C.appendants.length + P - (q * C.appendants.length + p) = C.appendants.length - p + P := by
    omega
  rw [len, total_plus]
  have whole : total (height C s) (q * C.appendants.length) (p + (C.appendants.length - p + P) +
      (C.appendants.length - P)) = 2 * ((C.appendants.flatMap appendantBlocks).map s).sum := by
    rw [show p + (C.appendants.length - p + P) + (C.appendants.length - P) =
        C.appendants.length + C.appendants.length by omega, total_add, ← eq1, pass_total b, pass_total b]
    omega
  rw [total_add, total_add] at whole
  rw [show q * C.appendants.length + (p + (C.appendants.length - p + P)) = (q + 1) * C.appendants.length + P by
    omega, tail_total b] at whole
  have front := total_nonneg _ hn (q * C.appendants.length) p
  have twice := b.twice
  have room := b.room
  have count : ((C.appendants.length - p + P : Nat) : Int) * K ≤ ((C.appendants.length + P : Nat) : Int) * K :=
    Int.mul_le_mul_of_nonneg_right (by omega) b.cost
  omega

theorem R_first (b : Bounds C P s V K g margin) (tape : List Sym) (slack : Int) (start : V - g ≤ slack) :
    R C P s K margin slack (Progress.first tape) := by
  have w := window b 0 0 (Nat.zero_le _)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.one_mul, Nat.sub_zero] at w
  have split := total_add (fun i => height C s i + K) 0 P C.appendants.length
  rw [Nat.zero_add, Nat.add_comm P] at split
  have rest := total_nonneg (fun i => height C s i + K)
    (fun i => by have := height_nonneg b i; have := b.cost; omega) P C.appendants.length
  show margin + total (fun i => height C s i + K) 0 (P - 0) ≤ slack
  rw [Nat.sub_zero]
  omega

theorem pass_start (c : Progress) : last C P c = pass C c * C.appendants.length + P := by
  unfold last pass
  split <;> simp

theorem next_append (b : Bounds C P s V K g margin) (tape : List Sym) (n : Nat) (c : Progress)
    (hc : C.trace tape n = some c) (later : AppendsIn C P tape (pass C c)) : c.step < last C P c := by
  obtain ⟨hs, hl, hm⟩ := C.trace_last tape n c hc
  obtain ⟨m, lo, hi, d, hd, ha⟩ := later
  rw [pass_start]
  have after : c.last < (m : Int) := by
    unfold pass at lo
    split at lo
    · omega
    · have e := Nat.div_add_mod c.last.toNat C.appendants.length
      have f := Nat.mod_lt c.last.toNat b.pos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at lo
      omega
  have : ¬ m < n := fun lt => by have := hm m lt d hd ha; omega
  omega

theorem R_step_bound (b : Bounds C P s V K g margin) (tape : List Sym) (n : Nat) (c : Progress)
    (hc : C.trace tape n = some c) (later : AppendsIn C P tape (pass C c)) (slack : Int)
    (r : R C P s K margin slack c) : margin + height C s c.step + K ≤ slack := by
  have lt := next_append b tape n c hc later
  unfold R at r
  rw [show last C P c - c.step = (last C P c - c.step - 1) + 1 by omega] at r
  simp only [total] at r
  have := total_nonneg (fun i => height C s i + K)
    (fun i => by have := height_nonneg b i; have := b.cost; omega) (c.step + 1) (last C P c - c.step - 1)
  omega

theorem slack_carries (b : Bounds C P s V K g margin) (tape : List Sym) (n : Nat) (c c' : Progress)
    (hc : C.trace tape n = some c) (later : AppendsIn C P tape (pass C c)) (slack slack' : Int)
    (r : R C P s K margin slack c) (st : SlackStep C s V K g slack slack' c) (adv : C.advance c = some c') :
    margin + height C s c.step + K ≤ slack ∧ R C P s K margin slack' c' := by
  refine ⟨R_step_bound b tape n c hc later slack r, ?_⟩
  have lt := next_append b tape n c hc later
  unfold CyclicTagSystem.advance at adv
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp adv
  unfold SlackStep at st
  unfold R
  cases ha : C.appends c with
  | true =>
    rw [ha, ite_eq_left rfl] at st
    have pos : c.step % C.appendants.length < P := by
      apply Classical.byContradiction
      intro big
      unfold CyclicTagSystem.appends at ha
      rw [decide_eq_true_eq] at ha
      exact ha.2 (b.empty _ (by omega) (Nat.mod_lt _ b.pos))
    have e := Nat.div_add_mod c.step C.appendants.length
    rw [Nat.mul_comm] at e
    have w := window b (c.step / C.appendants.length) (c.step % C.appendants.length + 1)
      (by have := b.short; omega)
    rw [show c.step / C.appendants.length * C.appendants.length + (c.step % C.appendants.length + 1) = c.step + 1 by
      omega] at w
    have el : last C P ⟨c.step + 1, p.2, if true then (c.step : Int) else c.last⟩ =
        (c.step / C.appendants.length + 1) * C.appendants.length + P := by
      unfold last
      rw [ite_eq_right (show ¬ ((if true then (c.step : Int) else c.last) < 0) by simp)]
      simp
    rw [el]
    show margin + total (fun i => height C s i + K) (c.step + 1)
      ((c.step / C.appendants.length + 1) * C.appendants.length + P - (c.step + 1)) ≤ slack'
    omega
  | false =>
    rw [ha, ite_eq_right (by simp)] at st
    have el : last C P ⟨c.step + 1, p.2, if false then (c.step : Int) else c.last⟩ = last C P c := rfl
    rw [el]
    show margin + total _ (c.step + 1) (last C P c - (c.step + 1)) ≤ slack'
    unfold R at r
    rw [show last C P c - c.step = (last C P c - (c.step + 1)) + 1 by omega] at r
    simp only [total] at r
    omega

end

theorem empty_of_tag (M : TM) (cfg : TMConfig M) (i : Nat)
    (hi : paddedSize (tagOrder M.m (M.t + 2)).length ≤ i) : (cyclicOfTM M cfg).appendants.getD i [] = [] := by
  show (cyclicOfTag (tagOfTM M cfg) (tagOrder M.m (M.t + 2))).appendants.getD i [] = []
  have small := paddedSize_ge (tagOrder M.m (M.t + 2)).length
  unfold cyclicOfTag
  simp only [List.getD_eq_getElem?_getD]
  rw [List.append_assoc, List.getElem?_append_right (by simp; omega), List.replicate_append_replicate,
    List.getElem?_replicate]
  split <;> rfl

theorem appends_of_live (M : TM) (cfg : TMConfig M) (j : Nat) (h : (tagOfTM M cfg).Live (tagTape M cfg) j) :
    AppendsIn (cyclicOfTM M cfg) (paddedSize (tagOrder M.m (M.t + 2)).length) (cyclicTapeOfTM M cfg) j := by
  obtain ⟨k, hk, r, hrun, happ⟩ := appends_in_pass M cfg j h
  have low : k < paddedSize (tagOrder M.m (M.t + 2)).length := by
    apply Classical.byContradiction
    intro big
    exact happ (empty_of_tag M cfg k (by omega))
  have htr := (cyclicOfTM M cfg).trace_run (cyclicTapeOfTM M cfg) (j * (cyclicOfTM M cfg).appendants.length + k)
  rw [hrun] at htr
  obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.mp htr
  rw [Prod.mk.injEq] at e
  refine ⟨_, Nat.le_add_right _ _, by omega, d, hd, ?_⟩
  unfold CyclicTagSystem.appends
  rw [decide_eq_true_eq, e.1, e.2]
  exact ⟨rfl, happ⟩

theorem twice_of_design (D : BlockDesign) (h : D.LeftVRequirement 76 80 60 43) (apps : List (List Sym))
    (right : List Block) (hr : rightBlocks apps = some right) :
    ∃ (a : Int) (s : Block → Int), D.aHeightScaled = some a ∧ (∀ b ∈ right, D.seamRowsScaled b = some (s b)) ∧
      2 * ((apps.flatMap appendantBlocks).map s).sum ≤ a * (leftV apps : Int) := by
  obtain ⟨a, s, ha, hs, two⟩ := D.twice_list_height h apps right hr
  refine ⟨a, s, ha, hs, ?_⟩
  unfold rightBlocks at hr
  split at hr
  · rename_i rest e
    have := Option.some.inj hr
    subst this
    rw [e]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append_int, List.sum_cons, List.sum_nil,
      Int.add_zero] at two ⊢
    omega
  · cases hr

end Slack

end Rule110
