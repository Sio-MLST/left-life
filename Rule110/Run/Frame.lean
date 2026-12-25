import Rule110.Run.Meeting

namespace Rule110

def Box (L R : Int) (T : Nat) (eL eR : Nat → Int) : Prop := ∀ t, t ≤ T → L ≤ eL t ∧ eR t ≤ R

structure Span (T : Nat) (eL eR : Nat → Int) (inp out : List PlacedGlider) : Prop where
  inJoined : Free.Joined inp
  inOrder : Free.Apart 0 inp
  outJoined : Free.Joined out
  outOrder : Free.Apart 0 out
  run : evolve T (rowOf inp) = rowOf out
  leftSlow : Slow eL T
  rightSlow : Slow eR T
  outside : ∀ t, t ≤ T → ∀ i,
    (i < eL t → evolve t (rowOf inp) i = etherRow (i + leftEther inp + 4 * t)) ∧
    (eR t ≤ i → evolve t (rowOf inp) i = etherRow (i + rightEther inp + 4 * t))
  quiet : ∀ t, t ≤ T → ∀ j, spatial (evolve t (rowOf inp)) j spatialF.length ≠ spatialF
  inNonempty : inp ≠ []
  outNonempty : out ≠ []
  edgesOrdered : ∀ t, t ≤ T → eL t ≤ eR t
  edgeFirst : ∀ g, out.head? = some g → eL T ≤ g.lo
  edgeLast : ∀ g, out.getLast? = some g → g.hi ≤ eR T

theorem _root_.Rule110.Meeting.span {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider}
    (h : Meeting T eL eR inp out) : Span T eL eR inp out := by
  have o := h.outOrder 0
  have id0 : out.map (advanceN 0) = out := List.map_id' out
  rw [id0] at o
  exact ⟨h.inJoined, h.inOrder, h.outJoined, o, h.run, h.leftSlow, h.rightSlow, h.outside, h.quiet,
    h.inNonempty, h.outNonempty, h.edgesOrdered, h.edgeFirst, h.edgeLast⟩

theorem Span.toMeeting {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (h : Span T eL eR inp out)
    (flies : Free.Flies out) (order : ∀ n, Free.Apart 0 (out.map (advanceN n))) : Meeting T eL eR inp out :=
  ⟨h.inJoined, h.inOrder, h.outJoined, flies, order, h.run, h.leftSlow, h.rightSlow, h.outside, h.quiet,
    h.inNonempty, h.outNonempty, h.edgesOrdered, h.edgeFirst, h.edgeLast⟩

def dist (t s : Nat) : Int := (((t - s) + (s - t) : Nat) : Int)

def lowEdge (E : Nat → Int) (t : Nat) : Nat → Int
  | 0 => E 0 + dist t 0
  | n + 1 => min (lowEdge E t n) (E (n + 1) + dist t (n + 1))

theorem lowEdge_le (E : Nat → Int) (t : Nat) : ∀ n s, s ≤ n → lowEdge E t n ≤ E s + dist t s
  | 0, s, h => by
    have : s = 0 := by omega
    subst this
    exact Int.le_refl _
  | n + 1, s, h => by
    show min (lowEdge E t n) (E (n + 1) + dist t (n + 1)) ≤ _
    by_cases c : s ≤ n
    · have := lowEdge_le E t n s c
      omega
    · have : s = n + 1 := by omega
      subst this
      omega

theorem le_lowEdge (E : Nat → Int) (t : Nat) (x : Int) :
    ∀ n, (∀ s, s ≤ n → x ≤ E s + dist t s) → x ≤ lowEdge E t n
  | 0, h => h 0 (Nat.le_refl _)
  | n + 1, h => by
    have a := le_lowEdge E t x n (fun s hs => h s (by omega))
    have b := h (n + 1) (Nat.le_refl _)
    show x ≤ min (lowEdge E t n) (E (n + 1) + dist t (n + 1))
    omega

theorem lowEdge_slow (E : Nat → Int) (T : Nat) : Slow (fun t => lowEdge E t T) T := by
  intro t _
  have one : ∀ a b : Nat, a = b + 1 ∨ b = a + 1 → lowEdge E a T - 1 ≤ lowEdge E b T := by
    intro a b h
    refine le_lowEdge E b _ T (fun s hs => ?_)
    have l := lowEdge_le E a T s hs
    have d : dist a s ≤ dist b s + 1 := by unfold dist; omega
    omega
  have x := one t (t + 1) (Or.inr rfl)
  have y := one (t + 1) t (Or.inl rfl)
  try dsimp only
  omega

theorem lowEdge_at (E : Nat → Int) (T t : Nat) (h : t ≤ T) : lowEdge E t T ≤ E t := by
  have := lowEdge_le E t T t h
  have d : dist t t = 0 := by unfold dist; omega
  omega

theorem lowEdge_keeps (E F : Nat → Int) (T : Nat) (slow : Slow F T) (le : ∀ t, t ≤ T → F t ≤ E t) :
    ∀ t, t ≤ T → F t ≤ lowEdge E t T := by
  have up : ∀ a k, a + k ≤ T → F a - k ≤ F (a + k) ∧ F (a + k) - k ≤ F a := by
    intro a k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero]
      omega
    | succ k ih =>
      intro h
      have i := ih (by omega)
      have s := slow (a + k) (by omega)
      rw [← Nat.add_assoc]
      omega
  intro t ht
  refine le_lowEdge E t _ T (fun s hs => ?_)
  have l := le s hs
  by_cases c : t ≤ s
  · have u := up t (s - t) (by omega)
    rw [show t + (s - t) = s by omega] at u
    have d : dist t s = ((s - t : Nat) : Int) := by unfold dist; omega
    omega
  · have u := up s (t - s) (by omega)
    rw [show s + (t - s) = t by omega] at u
    have d : dist t s = ((t - s : Nat) : Int) := by unfold dist; omega
    omega

theorem span_slowed {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider}
    (inJoined : Free.Joined inp) (inOrder : Free.Apart 0 inp) (outJoined : Free.Joined out)
    (outOrder : Free.Apart 0 out) (run : evolve T (rowOf inp) = rowOf out)
    (outside : ∀ t, t ≤ T → ∀ i,
      (i < eL t → evolve t (rowOf inp) i = etherRow (i + leftEther inp + 4 * t)) ∧
      (eR t ≤ i → evolve t (rowOf inp) i = etherRow (i + rightEther inp + 4 * t)))
    (quiet : ∀ t, t ≤ T → ∀ j, spatial (evolve t (rowOf inp)) j spatialF.length ≠ spatialF)
    (inNonempty : inp ≠ []) (outNonempty : out ≠ []) (edgesOrdered : ∀ t, t ≤ T → eL t ≤ eR t)
    (edgeFirst : ∀ g, out.head? = some g → eL T ≤ g.lo) (edgeLast : ∀ g, out.getLast? = some g → g.hi ≤ eR T) :
    ∃ eL' eR', Span T eL' eR' inp out ∧
      ∀ F G, Slow F T → Slow G T → (∀ t, t ≤ T → F t ≤ eL t) → (∀ t, t ≤ T → eR t ≤ G t) →
        ∀ t, t ≤ T → F t ≤ eL' t ∧ eR' t ≤ G t := by
  have left : ∀ t, t ≤ T → lowEdge eL t T ≤ eL t := fun t ht => lowEdge_at eL T t ht
  have right : ∀ t, t ≤ T → eR t ≤ -lowEdge (fun s => -eR s) t T := by
    intro t ht
    have := lowEdge_at (fun s => -eR s) T t ht
    omega
  refine ⟨fun t => lowEdge eL t T, fun t => -lowEdge (fun s => -eR s) t T,
    ⟨inJoined, inOrder, outJoined, outOrder, run, lowEdge_slow eL T, ?_, ?_, quiet, inNonempty, outNonempty,
      ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    have := lowEdge_slow (fun s => -eR s) T t ht
    try dsimp only at this ⊢
    omega
  · intro t ht i
    have l := left t ht
    have r := right t ht
    refine ⟨fun h => (outside t ht i).1 ?_, fun h => (outside t ht i).2 ?_⟩
    · (try dsimp only at h); omega
    · (try dsimp only at h); omega
  · intro t ht
    have l := left t ht
    have r := right t ht
    have := edgesOrdered t ht
    try dsimp only
    omega
  · intro g hg
    have := left T (Nat.le_refl _)
    have := edgeFirst g hg
    try dsimp only
    omega
  · intro g hg
    have := right T (Nat.le_refl _)
    have := edgeLast g hg
    try dsimp only
    omega
  · intro F G sF sG hF hG t ht
    refine ⟨lowEdge_keeps eL F T sF hF t ht, ?_⟩
    have := lowEdge_keeps (fun s => -eR s) (fun s => -G s) T
      (fun t ht => by have := sG t ht; (try dsimp only); omega)
      (fun t ht => by have := hG t ht; (try dsimp only); omega) t ht
    try dsimp only at this ⊢
    omega

theorem splice_le (x y : Row) (k : Nat → Int) (T : Nat) (hk : Slow k T)
    (h : ∀ t, t ≤ T → ∀ i, k t ≤ i → i ≤ k t + 1 → evolve t x i = evolve t y i) :
    ∀ t, t ≤ T → ∀ i,
      evolve t (fun j => if j ≤ k 0 then x j else y j) i = if i ≤ k t then evolve t x i else evolve t y i := by
  intro t
  induction t with
  | zero => intro _ i; rfl
  | succ t ih =>
    intro ht i
    have ih := ih (by omega)
    have h0 := h t (by omega)
    have hl : ∀ j, j ≤ k t + 1 → evolve t (fun j => if j ≤ k 0 then x j else y j) j = evolve t x j := by
      intro j hj
      rw [ih j]
      split
      · rfl
      · exact (h0 j (by omega) hj).symm
    have hr : ∀ j, k t ≤ j → evolve t (fun j => if j ≤ k 0 then x j else y j) j = evolve t y j := by
      intro j hj
      rw [ih j]
      split
      · exact h0 j hj (by omega)
      · rfl
    have sl : i ≤ k t → evolve (t + 1) (fun j => if j ≤ k 0 then x j else y j) i = evolve (t + 1) x i := by
      intro hi
      show step _ i = step _ i
      simp only [step]
      rw [hl (i - 1) (by omega), hl i (by omega), hl (i + 1) (by omega)]
    have sr : k t + 1 ≤ i → evolve (t + 1) (fun j => if j ≤ k 0 then x j else y j) i = evolve (t + 1) y i := by
      intro hi
      show step _ i = step _ i
      simp only [step]
      rw [hr (i - 1) (by omega), hr i (by omega), hr (i + 1) (by omega)]
    have hk' := hk t (by omega)
    split
    · by_cases hi : i ≤ k t
      · exact sl hi
      · rw [sr (by omega)]
        exact (h (t + 1) ht i (by omega) (by omega)).symm
    · by_cases hi : k t + 1 ≤ i
      · exact sr hi
      · rw [sl (by omega)]
        exact h (t + 1) ht i (by omega) (by omega)

theorem ether_left {p q N : Int} (h : ∀ i, i < N → etherRow (i + p) = etherRow (i + q)) : (p - q) % 14 = 0 := by
  have d : (14 : Int) ∣ p - q := by
    refine (etherRow_shift_iff (p - q)).mp (fun i => ?_)
    have m : (i - q - N).natAbs < 14 * ((i - q - N).natAbs + 1) := by omega
    generalize hM : (((i - q - N).natAbs + 1 : Nat) : Int) = M
    have e := h (i - q - 14 * M) (by omega)
    have a : etherRow (i + (p - q) + -(14 * M)) = etherRow (i + (p - q)) := etherRow_period _ _ (by omega)
    have b : etherRow (i + -(14 * M)) = etherRow i := etherRow_period _ _ (by omega)
    rw [← a, ← b, show i + (p - q) + -(14 * M) = i - q - 14 * M + p by omega,
      show i + -(14 * M) = i - q - 14 * M + q by omega]
    exact e
  omega

theorem ether_right {p q N : Int} (h : ∀ i, N ≤ i → etherRow (i + p) = etherRow (i + q)) : (p - q) % 14 = 0 := by
  have d : (14 : Int) ∣ p - q := by
    refine (etherRow_shift_iff (p - q)).mp (fun i => ?_)
    generalize hM : (((N - i + q).natAbs + 1 : Nat) : Int) = M
    have e := h (i - q + 14 * M) (by omega)
    have a : etherRow (i + (p - q) + 14 * M) = etherRow (i + (p - q)) := etherRow_period _ _ (by omega)
    have b : etherRow (i + 14 * M) = etherRow i := etherRow_period _ _ (by omega)
    rw [← a, ← b, show i + (p - q) + 14 * M = i - q + 14 * M + p by omega,
      show i + 14 * M = i - q + 14 * M + q by omega]
    exact e
  omega

theorem lo_hi (p : PlacedGlider) : p.lo ≤ p.hi := by
  show p.lo ≤ p.lo + (p.entry.2.2 : Int)
  omega

theorem row_before (c : PlacedGlider) (r : List PlacedGlider) (j : Int) (h : j < c.lo) :
    ∀ (A : List PlacedGlider) (P : Int), Crossing.row P (A ++ c :: r) j = Crossing.row P A j
  | [], P => Free.head_row P c r j h
  | a :: A, P => by
    have u : ∀ l, Crossing.row P (a :: l) j = if j < a.lo then etherRow (j + P)
        else if j < a.hi then a.entry.2.1.testBit (j - a.lo).toNat else Crossing.row a.rightPhase l j :=
      fun _ => rfl
    rw [List.cons_append, u, u, row_before c r j h A a.rightPhase]

theorem rowOf_before (a : PlacedGlider) (A : List PlacedGlider) (c : PlacedGlider) (r : List PlacedGlider)
    (j : Int) (h : j < c.lo) : rowOf (a :: A ++ c :: r) j = rowOf (a :: A) j :=
  row_before c r j h (a :: A) a.leftPhase

theorem apart_last : ∀ (l : List PlacedGlider) (a z : PlacedGlider), Free.Apart 0 (a :: l) →
    (a :: l).getLast? = some z → a.hi ≤ z.hi
  | [], a, z, _, hz => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hz
    subst hz
    omega
  | b :: l, a, z, h, hz => by
    rw [List.getLast?_cons_cons] at hz
    have ih := apart_last l b z h.2 hz
    have h1 : a.hi + 0 ≤ b.lo := h.1
    have := lo_hi b
    omega

theorem row_eq_rowOf (P : Int) (c : PlacedGlider) (r : List PlacedGlider) (h : (P - c.leftPhase) % 14 = 0) :
    Crossing.row P (c :: r) = rowOf (c :: r) :=
  placeRow_phase h _

theorem row_after (c : PlacedGlider) (r : List PlacedGlider) (j : Int) :
    ∀ (A : List PlacedGlider) (a z : PlacedGlider), (a :: A).getLast? = some z →
      Free.Apart 0 (a :: A ++ c :: r) → Free.Joined (a :: A ++ c :: r) → z.hi ≤ j →
      rowOf (a :: A ++ c :: r) j = rowOf (c :: r) j
  | [], a, z, hz, _, hj, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hz
    subst hz
    have := lo_hi a
    have u : rowOf (a :: c :: r) j = if j < a.lo then etherRow (j + a.leftPhase)
        else if j < a.hi then a.entry.2.1.testBit (j - a.lo).toNat else Crossing.row a.rightPhase (c :: r) j := rfl
    show rowOf (a :: c :: r) j = _
    rw [u, ite_eq_right (by omega), ite_eq_right (by omega), row_eq_rowOf _ _ _ hj.1]
  | b :: A, a, z, hz, ho, hj, h => by
    rw [List.getLast?_cons_cons] at hz
    have h1 : a.hi + 0 ≤ b.lo := ho.1
    have mono : b.hi ≤ z.hi := by
      have split : ∀ (l : List PlacedGlider) (x : PlacedGlider), Free.Apart 0 (x :: l ++ c :: r) →
          Free.Apart 0 (x :: l) := by
        intro l
        induction l with
        | nil => intro _ _; trivial
        | cons y l ih => intro x hx; exact ⟨hx.1, ih y hx.2⟩
      exact apart_last A b z (split A b ho.2) hz
    have := lo_hi a
    have := lo_hi b
    have u : rowOf (a :: b :: A ++ c :: r) j = if j < a.lo then etherRow (j + a.leftPhase)
        else if j < a.hi then a.entry.2.1.testBit (j - a.lo).toNat
        else Crossing.row a.rightPhase (b :: A ++ c :: r) j := rfl
    have e : Crossing.row a.rightPhase (b :: A ++ c :: r) = rowOf (b :: A ++ c :: r) :=
      row_eq_rowOf _ b (A ++ c :: r) hj.1
    rw [u, ite_eq_right (by omega), ite_eq_right (by omega), e]
    exact row_after c r j A b z hz ho.2 hj.2 h

theorem rowOf_ether : ∀ (l : List PlacedGlider) (a z : PlacedGlider), (a :: l).getLast? = some z →
    Free.Apart 0 (a :: l) → Free.Joined (a :: l) → ∀ j, z.hi ≤ j →
    rowOf (a :: l) j = etherRow (j + rightEther (a :: l))
  | [], a, z, hz, _, _, j, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hz
    subst hz
    have := lo_hi a
    have u : rowOf [a] j = if j < a.lo then etherRow (j + a.leftPhase)
        else if j < a.hi then a.entry.2.1.testBit (j - a.lo).toNat else etherRow (j + a.rightPhase) := rfl
    rw [u, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  | b :: l, a, z, hz, ho, hj, j, h => by
    have e := row_after b l j [] a a rfl ho hj (by
      rw [List.getLast?_cons_cons] at hz
      have h1 : a.hi + 0 ≤ b.lo := ho.1
      have := apart_last l b z ho.2 hz
      have := lo_hi b
      omega)
    rw [List.getLast?_cons_cons] at hz
    change rowOf (a :: b :: l) j = rowOf (b :: l) j at e
    rw [e]
    exact rowOf_ether l b z hz ho.2 hj.2 j h

theorem joined_append (c : PlacedGlider) (r : List PlacedGlider) :
    ∀ (l : List PlacedGlider) (a : PlacedGlider), Free.Joined (a :: l ++ c :: r) ↔
      Free.Joined (a :: l) ∧ (rightEther (a :: l) - c.leftPhase) % 14 = 0 ∧ Free.Joined (c :: r)
  | [], _ => ⟨fun h => ⟨trivial, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
  | b :: l, a => by
    constructor
    · intro h
      have i := (joined_append c r l b).mp h.2
      exact ⟨⟨h.1, i.1⟩, i.2.1, i.2.2⟩
    · intro h
      exact ⟨h.1.1, (joined_append c r l b).mpr ⟨h.1.2, h.2.1, h.2.2⟩⟩

theorem apart_append (c : PlacedGlider) (r : List PlacedGlider) :
    ∀ (l : List PlacedGlider) (a z : PlacedGlider), (a :: l).getLast? = some z →
      (Free.Apart 0 (a :: l ++ c :: r) ↔ Free.Apart 0 (a :: l) ∧ z.hi ≤ c.lo ∧ Free.Apart 0 (c :: r))
  | [], a, z, hz => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hz
    subst hz
    constructor
    · intro h
      have h1 : a.hi + 0 ≤ c.lo := h.1
      exact ⟨trivial, by omega, h.2⟩
    · intro h
      exact ⟨show a.hi + 0 ≤ c.lo by omega, h.2.2⟩
  | b :: l, a, z, hz => by
    rw [List.getLast?_cons_cons] at hz
    have i := apart_append c r l b z hz
    constructor
    · intro h
      have j := i.mp h.2
      exact ⟨⟨h.1, j.1⟩, j.2.1, j.2.2⟩
    · intro h
      exact ⟨h.1.1, i.mpr ⟨h.1.2, h.2.1, h.2.2⟩⟩

theorem rowOf_join (a : PlacedGlider) (A : List PlacedGlider) (c : PlacedGlider) (r : List PlacedGlider)
    (z : PlacedGlider) (k : Int) (hz : (a :: A).getLast? = some z) (ho : Free.Apart 0 (a :: A ++ c :: r))
    (hj : Free.Joined (a :: A ++ c :: r))
    (h1 : ∀ j, k < j → j < c.lo → rowOf (a :: A) j = rowOf (c :: r) j)
    (h2 : ∀ j, c.lo ≤ j → j ≤ k → rowOf (a :: A) j = rowOf (c :: r) j) :
    rowOf (a :: A ++ c :: r) = fun j => if j ≤ k then rowOf (a :: A) j else rowOf (c :: r) j := by
  funext j
  have zc := ((apart_append c r A a z hz).mp ho).2.1
  show _ = if j ≤ k then rowOf (a :: A) j else rowOf (c :: r) j
  by_cases h : j < c.lo
  · rw [rowOf_before a A c r j h]
    split
    · rfl
    · exact h1 j (by omega) h
  · rw [row_after c r j A a z hz ho hj (by omega)]
    split
    · exact (h2 j (by omega) (by omega)).symm
    · rfl

theorem frame {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (h : Span T eL eR inp out)
    (A B : List PlacedGlider)
    (hj : Free.Joined (A ++ inp ++ B)) (ho : Free.Apart 0 (A ++ inp ++ B))
    (hA : Free.Flies A) (hB : Free.Flies B)
    (hAo : ∀ t, t ≤ T → Free.Apart 0 (A.map (advanceN t))) (hBo : Free.Apart 0 (B.map (advanceN T)))
    (hAc : ∀ t, t ≤ T → ∀ a, A.getLast? = some a → (advanceN t a).hi + 2 ≤ eL t)
    (hBc : ∀ t, t ≤ T → ∀ b, B.head? = some b → eR t + 2 ≤ (advanceN t b).lo) :
    evolve T (rowOf (A ++ inp ++ B)) = rowOf (A.map (advanceN T) ++ out ++ B.map (advanceN T)) ∧
      Free.Joined (A.map (advanceN T) ++ out ++ B.map (advanceN T)) ∧
      Free.Apart 0 (A.map (advanceN T) ++ out ++ B.map (advanceN T)) ∧
      ∀ t, t ≤ T → ∀ i,
        (∀ z, A.getLast? = some z → i < eL t →
          evolve t (rowOf (A ++ inp ++ B)) i = rowOf (A.map (advanceN t)) i) ∧
        ((∀ z, A.getLast? = some z → (advanceN t z).hi ≤ i) → (∀ b, B.head? = some b → i < (advanceN t b).lo) →
          evolve t (rowOf (A ++ inp ++ B)) i = evolve t (rowOf inp) i) ∧
        (∀ b, B.head? = some b → eR t ≤ i →
          evolve t (rowOf (A ++ inp ++ B)) i = rowOf (B.map (advanceN t)) i) := by
  have hw := h.edgesOrdered
  have hfirst := h.edgeFirst
  have hlast := h.edgeLast
  cases inp with
  | nil => exact absurd rfl h.inNonempty
  | cons c il =>
  cases out with
  | nil => exact absurd rfl h.outNonempty
  | cons o ol =>
  rw [List.append_assoc] at hj ho
  rw [List.append_assoc, List.append_assoc]
  have id0 : ∀ l : List PlacedGlider, l.map (advanceN 0) = l := fun l => List.map_id' l
  have out0 : Free.Apart 0 (o :: ol) := h.outOrder
  have eqL : (o.leftPhase - (c.leftPhase + 4 * (T : Int))) % 14 = 0 := by
    refine ether_left (N := eL T) (fun i hi => ?_)
    have a := (h.outside T (Nat.le_refl _) i).1 hi
    rw [h.run] at a
    have b : rowOf (o :: ol) i = etherRow (i + o.leftPhase) :=
      Free.head_row _ _ _ _ (by have := hfirst o rfl; omega)
    rw [← b, a, Int.add_assoc]
    rfl
  obtain ⟨zo, hzo⟩ : ∃ z, (o :: ol).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
  have eqR : (rightEther (o :: ol) - (rightEther (c :: il) + 4 * (T : Int))) % 14 = 0 := by
    have zr := hlast zo hzo
    refine ether_right (N := eR T) (fun i hi => ?_)
    have a := (h.outside T (Nat.le_refl _) i).2 hi
    rw [h.run] at a
    have b := rowOf_ether ol o zo hzo out0 h.outJoined i (by omega)
    rw [← b, a, Int.add_assoc]
  have mid : (∀ t, t ≤ T → ∀ i, i ≤ eR t → evolve t (rowOf (c :: il ++ B)) i = evolve t (rowOf (c :: il)) i) ∧
      evolve T (rowOf (c :: il ++ B)) = rowOf (o :: ol ++ B.map (advanceN T)) ∧
      Free.Joined (o :: ol ++ B.map (advanceN T)) ∧ Free.Apart 0 (o :: ol ++ B.map (advanceN T)) ∧
      (∀ t, t ≤ T → ∀ i,
        ((∀ b, B.head? = some b → i < (advanceN t b).lo) →
          evolve t (rowOf (c :: il ++ B)) i = evolve t (rowOf (c :: il)) i) ∧
        (∀ b, B.head? = some b → eR t ≤ i →
          evolve t (rowOf (c :: il ++ B)) i = rowOf (B.map (advanceN t)) i)) := by
    cases B with
    | nil =>
      simp only [List.map_nil, List.append_nil]
      exact ⟨by intros; trivial, h.run, h.outJoined, out0,
        fun t _ i => by simp⟩
    | cons b bl =>
      have jXB : Free.Joined (c :: il ++ b :: bl) := by
        cases A with
        | nil => exact hj
        | cons a al => exact ((joined_append c (il ++ b :: bl) al a).mp hj).2.2
      have oXB : Free.Apart 0 (c :: il ++ b :: bl) := by
        cases A with
        | nil => exact ho
        | cons a al =>
          exact ((apart_append c (il ++ b :: bl) al a _ (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _))).mp ho).2.2
      have jb := (joined_append b bl il c).mp jXB
      obtain ⟨zi, hzi⟩ : ∃ z, (c :: il).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
      have fB : ∀ t, evolve t (rowOf (b :: bl)) = rowOf ((b :: bl).map (advanceN t)) := hB
      have etherB : ∀ t, t ≤ T → ∀ i, i < eR t + 2 →
          evolve t (rowOf (b :: bl)) i = etherRow (i + (advanceN t b).leftPhase) := by
        intro t ht i hi
        rw [fB t]
        have := hBc t ht b rfl
        exact Free.head_row _ _ _ _ (by omega)
      have overlap : ∀ t, t ≤ T → ∀ i, eR t ≤ i → i ≤ eR t + 1 →
          evolve t (rowOf (c :: il)) i = evolve t (rowOf (b :: bl)) i := by
        intro t ht i h1 h2
        rw [(h.outside t ht i).2 h1, etherB t ht i (by omega)]
        apply etherRow_congr
        have p := (Free.advanceN_sides t b).2
        have q := jb.2.1
        omega
      have start : rowOf (c :: il ++ b :: bl) =
          fun j => if j ≤ eR 0 then rowOf (c :: il) j else rowOf (b :: bl) j := by
        have far : eR 0 + 2 ≤ b.lo := hBc 0 (Nat.zero_le _) b rfl
        refine rowOf_join c il b bl zi (eR 0) hzi oXB jXB (fun j h1 h2 => ?_) (fun j h1 h2 => by omega)
        have a : rowOf (c :: il) j = etherRow (j + rightEther (c :: il) + 4 * ((0 : Nat) : Int)) :=
          (h.outside 0 (Nat.zero_le _) j).2 (by omega)
        have d : rowOf (b :: bl) j = etherRow (j + b.leftPhase) := Free.head_row _ _ _ _ h2
        rw [a, d]
        apply etherRow_congr
        have q := jb.2.1
        omega
      have sp := splice_le (rowOf (c :: il)) (rowOf (b :: bl)) eR T h.rightSlow overlap
      rw [← start] at sp
      have oB : Free.Apart 0 (o :: ol ++ (b :: bl).map (advanceN T)) := by
        refine (apart_append (advanceN T b) (bl.map (advanceN T)) ol o zo hzo).mpr ⟨out0, ?_, hBo⟩
        have := hlast zo hzo
        have := hBc T (Nat.le_refl _) b rfl
        omega
      have phB : (rightEther (o :: ol) - (advanceN T b).leftPhase) % 14 = 0 := by
        have p := (Free.advanceN_sides T b).2
        have q := jb.2.1
        omega
      have jB : Free.Joined (o :: ol ++ (b :: bl).map (advanceN T)) :=
        (joined_append (advanceN T b) (bl.map (advanceN T)) ol o).mpr
          ⟨h.outJoined, phB, Free.joined_advance T (b :: bl) jb.2.2⟩
      have regions : ∀ t, t ≤ T → ∀ i,
          ((∀ b', (b :: bl).head? = some b' → i < (advanceN t b').lo) →
            evolve t (rowOf (c :: il ++ b :: bl)) i = evolve t (rowOf (c :: il)) i) ∧
          (∀ b', (b :: bl).head? = some b' → eR t ≤ i →
            evolve t (rowOf (c :: il ++ b :: bl)) i = rowOf ((b :: bl).map (advanceN t)) i) := by
        intro t ht i
        have same : eR t ≤ i → i < (advanceN t b).lo →
            evolve t (rowOf (c :: il)) i = evolve t (rowOf (b :: bl)) i := by
          intro h1 h2
          have e1 : evolve t (rowOf (b :: bl)) i = etherRow (i + (advanceN t b).leftPhase) := by
            rw [fB t]
            exact Free.head_row _ _ _ _ h2
          rw [(h.outside t ht i).2 h1, e1]
          apply etherRow_congr
          have p := (Free.advanceN_sides t b).2
          have q := jb.2.1
          omega
        refine ⟨fun hi => ?_, fun _ _ hi => ?_⟩
        · have lo := hi b rfl
          rw [sp t ht i]
          split
          · rfl
          · exact (same (by omega) lo).symm
        · rw [sp t ht i, ← fB t]
          split
          · have far := hBc t ht b rfl
            have : i = eR t := by omega
            exact same hi (by omega)
          · rfl
      refine ⟨fun t ht i hi => by rw [sp t ht i, ite_eq_left hi], ?_, jB, oB, regions⟩
      have finish : rowOf (o :: ol ++ (b :: bl).map (advanceN T)) =
          fun j => if j ≤ eR T then rowOf (o :: ol) j else rowOf ((b :: bl).map (advanceN T)) j := by
        have far := hBc T (Nat.le_refl _) b rfl
        have near := hlast zo hzo
        refine rowOf_join o ol (advanceN T b) (bl.map (advanceN T)) zo (eR T) hzo oB jB
          (fun j h1 h2 => ?_) (fun j h1 h2 => by omega)
        have a := rowOf_ether ol o zo hzo out0 h.outJoined j (by omega)
        have d : rowOf (advanceN T b :: bl.map (advanceN T)) j = etherRow (j + (advanceN T b).leftPhase) :=
          Free.head_row _ _ _ _ h2
        rw [a, d]
        exact etherRow_congr (by omega)
      funext i
      rw [sp T (Nat.le_refl _) i, finish, h.run, fB T]
  obtain ⟨near, run, jY, oY, regions⟩ := mid
  cases A with
  | nil => exact ⟨run, jY, oY, fun t ht i =>
      ⟨fun z hz => (by cases hz), fun _ hb => (regions t ht i).1 hb, fun b hb hi => (regions t ht i).2 b hb hi⟩⟩
  | cons a al =>
    obtain ⟨z, hz⟩ : ∃ z, (a :: al).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
    have jAX := (joined_append c (il ++ B) al a).mp hj
    have oAX := (apart_append c (il ++ B) al a z hz).mp ho
    have fA : ∀ t, evolve t (rowOf (a :: al)) = rowOf ((a :: al).map (advanceN t)) := hA
    have last : ∀ t, ((a :: al).map (advanceN t)).getLast? = some (advanceN t z) := by
      intro t
      rw [List.getLast?_map, hz]
      rfl
    have rA : ∀ t, (rightEther ((a :: al).map (advanceN t)) - (rightEther (a :: al) + 4 * (t : Int))) % 14 = 0 := by
      intro t
      obtain ⟨w, w1, w2⟩ := rightEther_map (advanceN t) a al
      have p := (Free.advanceN_sides t w).1
      rw [w1, w2]
      omega
    have etherA : ∀ t, t ≤ T → ∀ i, (advanceN t z).hi ≤ i →
        rowOf ((a :: al).map (advanceN t)) i = etherRow (i + rightEther ((a :: al).map (advanceN t))) := by
      intro t ht i hi
      exact rowOf_ether (al.map (advanceN t)) (advanceN t a) (advanceN t z) (last t) (hAo t ht)
        (Free.joined_advance t (a :: al) jAX.1) i hi
    have etherX : ∀ t, t ≤ T → ∀ i, i < eL t →
        evolve t (rowOf (c :: il ++ B)) i = etherRow (i + c.leftPhase + 4 * (t : Int)) := by
      intro t ht i hi
      have := hw t ht
      rw [near t ht i (by omega)]
      exact (h.outside t ht i).1 hi
    have slow : Slow (fun t => eL t - 2) T := by
      intro t ht
      have := h.leftSlow t ht
      try dsimp only
      omega
    have overlap : ∀ t, t ≤ T → ∀ i, eL t - 2 ≤ i → i ≤ eL t - 2 + 1 →
        evolve t (rowOf (a :: al)) i = evolve t (rowOf (c :: il ++ B)) i := by
      intro t ht i h1 h2
      have := hAc t ht z hz
      rw [fA t, etherA t ht i (by omega), etherX t ht i (by omega)]
      apply etherRow_congr
      have p := rA t
      have q := jAX.2.1
      omega
    have start : rowOf (a :: al ++ (c :: il ++ B)) =
        fun j => if j ≤ eL 0 - 2 then rowOf (a :: al) j else rowOf (c :: il ++ B) j := by
      have zfar : z.hi + 2 ≤ eL 0 := hAc 0 (Nat.zero_le _) z hz
      have q := jAX.2.1
      refine rowOf_join a al c (il ++ B) z (eL 0 - 2) hz ho hj (fun j h1 h2 => ?_) (fun j h1 h2 => ?_)
      · have u := rowOf_ether al a z hz oAX.1 jAX.1 j (by omega)
        have d : rowOf (c :: (il ++ B)) j = etherRow (j + c.leftPhase) := Free.head_row _ _ _ _ h2
        rw [u, d]
        exact etherRow_congr (by omega)
      · have u := rowOf_ether al a z hz oAX.1 jAX.1 j (by have := oAX.2.1; omega)
        have d : rowOf (c :: il ++ B) j = etherRow (j + c.leftPhase + 4 * ((0 : Nat) : Int)) :=
          etherX 0 (Nat.zero_le _) j (by omega)
        change rowOf (a :: al) j = rowOf (c :: il ++ B) j
        rw [u, d]
        apply etherRow_congr
        omega
    have sp := splice_le (rowOf (a :: al)) (rowOf (c :: il ++ B)) (fun t => eL t - 2) T slow overlap
    rw [← start] at sp
    have zT : (advanceN T z).hi + 2 ≤ eL T := hAc T (Nat.le_refl _) z hz
    have oT : eL T ≤ o.lo := hfirst o rfl
    have oAY : Free.Apart 0 ((a :: al).map (advanceN T) ++ (o :: ol ++ B.map (advanceN T))) :=
      (apart_append o (ol ++ B.map (advanceN T)) (al.map (advanceN T)) (advanceN T a) (advanceN T z)
        (last T)).mpr ⟨hAo T (Nat.le_refl _), by omega, oY⟩
    have phA : (rightEther ((a :: al).map (advanceN T)) - o.leftPhase) % 14 = 0 := by
      have p := rA T
      have q := jAX.2.1
      omega
    have jAY : Free.Joined ((a :: al).map (advanceN T) ++ (o :: ol ++ B.map (advanceN T))) :=
      (joined_append o (ol ++ B.map (advanceN T)) (al.map (advanceN T)) (advanceN T a)).mpr
        ⟨Free.joined_advance T (a :: al) jAX.1, phA, jY⟩
    have rows : ∀ t, t ≤ T → ∀ i,
        (∀ z', (a :: al).getLast? = some z' → i < eL t →
          evolve t (rowOf (a :: al ++ (c :: il ++ B))) i = rowOf ((a :: al).map (advanceN t)) i) ∧
        ((∀ z', (a :: al).getLast? = some z' → (advanceN t z').hi ≤ i) →
          (∀ b, B.head? = some b → i < (advanceN t b).lo) →
          evolve t (rowOf (a :: al ++ (c :: il ++ B))) i = evolve t (rowOf (c :: il)) i) ∧
        (∀ b, B.head? = some b → eR t ≤ i →
          evolve t (rowOf (a :: al ++ (c :: il ++ B))) i = rowOf (B.map (advanceN t)) i) := by
      intro t ht i
      have zc := hAc t ht z hz
      have same : (advanceN t z).hi ≤ i → i < eL t →
          rowOf ((a :: al).map (advanceN t)) i = evolve t (rowOf (c :: il ++ B)) i := by
        intro h1 h2
        rw [etherA t ht i h1, etherX t ht i h2]
        apply etherRow_congr
        have p := rA t
        have q := jAX.2.1
        omega
      have far : (advanceN t z).hi ≤ i →
          evolve t (rowOf (a :: al ++ (c :: il ++ B))) i = evolve t (rowOf (c :: il ++ B)) i := by
        intro h1
        rw [sp t ht i]
        split
        · rw [fA t]
          exact same h1 (by omega)
        · rfl
      refine ⟨fun _ _ hi => ?_, fun h1 h2 => ?_, fun b hb hi => ?_⟩
      · rw [sp t ht i, ← fA t]
        split
        · rfl
        · rw [fA t]
          exact (same (by omega) hi).symm
      · rw [far (h1 z hz)]
        exact (regions t ht i).1 h2
      · have := hw t ht
        rw [far (by omega)]
        exact (regions t ht i).2 b hb hi
    refine ⟨?_, jAY, oAY, rows⟩
    have finish : rowOf ((a :: al).map (advanceN T) ++ (o :: ol ++ B.map (advanceN T))) =
        fun j => if j ≤ eL T - 2 then rowOf ((a :: al).map (advanceN T)) j
          else rowOf (o :: ol ++ B.map (advanceN T)) j := by
      refine rowOf_join (advanceN T a) (al.map (advanceN T)) o (ol ++ B.map (advanceN T)) (advanceN T z)
        (eL T - 2) (last T) oAY jAY (fun j h1 h2 => ?_) (fun j h1 h2 => by omega)
      have u : rowOf (advanceN T a :: al.map (advanceN T)) j =
          etherRow (j + rightEther ((a :: al).map (advanceN T))) :=
        etherA T (Nat.le_refl _) j (by omega)
      have d : rowOf (o :: (ol ++ B.map (advanceN T))) j = etherRow (j + o.leftPhase) := Free.head_row _ _ _ _ h2
      rw [u, d]
      exact etherRow_congr (by omega)
    funext i
    rw [sp T (Nat.le_refl _) i, finish, run, fA T]

theorem flight_span_box (gs : List PlacedGlider) (ne : gs ≠ []) (hj : Free.Joined gs) (n : Nat) (hf : FliesFor n gs)
    (ha : ∀ t, t ≤ n → Free.Apart 0 (gs.map (advanceN t)))
    (hq : ∀ t, t ≤ n → ∀ j, spatial (rowOf (gs.map (advanceN t))) j spatialF.length ≠ spatialF) :
    ∃ eL eR, Span n eL eR gs (gs.map (advanceN n)) ∧
      ∀ L R, (∀ t, t ≤ n → ∀ a, gs.head? = some a → L ≤ (advanceN t a).lo) →
        (∀ t, t ≤ n → ∀ z, gs.getLast? = some z → (advanceN t z).hi ≤ R) → Box L R n eL eR := by
  cases gs with
  | nil => exact absurd rfl ne
  | cons a l =>
    have id0 : (a :: l).map (advanceN 0) = a :: l := List.map_id' _
    obtain ⟨z, hz⟩ : ∃ z, (a :: l).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
    have last : ∀ t, ((a :: l).map (advanceN t)).getLast? = some (advanceN t z) := by
      intro t
      rw [List.getLast?_map, hz]
      rfl
    have order : ∀ t, t ≤ n → (advanceN t a).lo ≤ (advanceN t z).hi := by
      intro t ht
      have := apart_last (l.map (advanceN t)) (advanceN t a) (advanceN t z) (ha t ht) (last t)
      have := lo_hi (advanceN t a)
      omega
    have o0 := ha 0 (Nat.zero_le _)
    rw [id0] at o0
    have outside : ∀ t, t ≤ n → ∀ i,
        (i < (advanceN t a).lo → evolve t (rowOf (a :: l)) i = etherRow (i + leftEther (a :: l) + 4 * t)) ∧
        ((advanceN t z).hi ≤ i → evolve t (rowOf (a :: l)) i = etherRow (i + rightEther (a :: l) + 4 * t)) := by
      intro t ht i
      rw [hf t ht]
      constructor
      · intro hi
        have e : rowOf ((a :: l).map (advanceN t)) i = etherRow (i + (advanceN t a).leftPhase) :=
          Free.head_row _ _ _ _ hi
        rw [e]
        apply etherRow_congr
        have p := (Free.advanceN_sides t a).2
        show (i + (advanceN t a).leftPhase - (i + a.leftPhase + 4 * (t : Int))) % 14 = 0
        omega
      · intro hi
        have e : rowOf ((a :: l).map (advanceN t)) i =
            etherRow (i + rightEther ((a :: l).map (advanceN t))) :=
          rowOf_ether (l.map (advanceN t)) (advanceN t a) (advanceN t z) (last t) (ha t ht)
            (Free.joined_advance t (a :: l) hj) i hi
        rw [e]
        apply etherRow_congr
        obtain ⟨w, w1, w2⟩ := rightEther_map (advanceN t) a l
        have p := (Free.advanceN_sides t w).1
        rw [w1, w2]
        omega
    obtain ⟨eL, eR, s, keeps⟩ := span_slowed (T := n) (eL := fun t => (advanceN t a).lo)
      (eR := fun t => (advanceN t z).hi) (inp := a :: l) (out := (a :: l).map (advanceN n)) hj o0
      (Free.joined_advance n _ hj) (ha n (Nat.le_refl _)) (hf n (Nat.le_refl _)) outside
      (fun t ht j => by rw [hf t ht]; exact hq t ht j) ne (by simp) order
      (fun g hg => by
        have : advanceN n a = g := Option.some.inj hg
        subst this
        exact Int.le_refl _)
      (fun g hg => by
        rw [last n] at hg
        have := Option.some.inj hg
        subst this
        exact Int.le_refl _)
    refine ⟨eL, eR, s, fun L R hL hR t ht => ?_⟩
    exact keeps (fun _ => L) (fun _ => R) (fun _ _ => by dsimp only; omega) (fun _ _ => by dsimp only; omega)
      (fun t ht => hL t ht a rfl) (fun t ht => hR t ht z hz) t ht

theorem flight_span (gs : List PlacedGlider) (ne : gs ≠ []) (hj : Free.Joined gs) (n : Nat) (hf : FliesFor n gs)
    (ha : ∀ t, t ≤ n → Free.Apart 0 (gs.map (advanceN t)))
    (hq : ∀ t, t ≤ n → ∀ j, spatial (rowOf (gs.map (advanceN t))) j spatialF.length ≠ spatialF) :
    ∃ eL eR, Span n eL eR gs (gs.map (advanceN n)) := by
  obtain ⟨eL, eR, s, _⟩ := flight_span_box gs ne hj n hf ha hq
  exact ⟨eL, eR, s⟩

theorem span_sides {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (h : Span T eL eR inp out) :
    (leftEther out - (leftEther inp + 4 * (T : Int))) % 14 = 0 ∧
      (rightEther out - (rightEther inp + 4 * (T : Int))) % 14 = 0 := by
  have hfirst := h.edgeFirst
  have hlast := h.edgeLast
  have hout := h.outNonempty
  have oJ := h.outJoined
  have oA := h.outOrder
  cases out with
  | nil => exact absurd rfl hout
  | cons o ol =>
    obtain ⟨z, hz⟩ : ∃ z, (o :: ol).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
    constructor
    · refine ether_left (N := eL T) (fun i hi => ?_)
      have a := (h.outside T (Nat.le_refl _) i).1 hi
      rw [h.run] at a
      have b : rowOf (o :: ol) i = etherRow (i + o.leftPhase) :=
        Free.head_row _ _ _ _ (by have := hfirst o rfl; omega)
      show etherRow (i + o.leftPhase) = _
      rw [← b, a, Int.add_assoc]
    · have zr := hlast z hz
      refine ether_right (N := eR T) (fun i hi => ?_)
      have a := (h.outside T (Nat.le_refl _) i).2 hi
      rw [h.run] at a
      have b := rowOf_ether ol o z hz oA oJ i (by omega)
      rw [← b, a, Int.add_assoc]

theorem Span.seq {T1 T2 : Nat} {eL1 eR1 eL2 eR2 : Nat → Int} {inp mid out : List PlacedGlider}
    (h1 : Span T1 eL1 eR1 inp mid) (h2 : Span T2 eL2 eR2 mid out) :
    ∃ eL eR, Span (T2 + T1) eL eR inp out ∧
      ∀ L R, Box L R T1 eL1 eR1 → Box L R T2 eL2 eR2 → Box L R (T2 + T1) eL eR := by
  have sides := span_sides h1
  have later : ∀ t, T1 ≤ t → evolve t (rowOf inp) = evolve (t - T1) (rowOf mid) := by
    intro t ht
    rw [← h1.run, ← evolve_add, show t - T1 + T1 = t by omega]
  obtain ⟨eL, eR, s, keeps⟩ := span_slowed (T := T2 + T1)
    (eL := fun t => if t < T1 then eL1 t else eL2 (t - T1))
    (eR := fun t => if t < T1 then eR1 t else eR2 (t - T1))
    (inp := inp) (out := out) h1.inJoined h1.inOrder h2.outJoined h2.outOrder
    (by rw [evolve_add, h1.run, h2.run])
    (fun t ht i => by
      by_cases c : t < T1
      · simp only [ite_eq_left c]
        exact h1.outside t (by omega) i
      · simp only [ite_eq_right c]
        rw [later t (by omega)]
        have o := h2.outside (t - T1) (by omega) i
        refine ⟨fun hi => ?_, fun hi => ?_⟩
        · rw [o.1 hi]
          apply etherRow_congr
          have := sides.1
          omega
        · rw [o.2 hi]
          apply etherRow_congr
          have := sides.2
          omega)
    (fun t ht j => by
      by_cases c : t < T1
      · exact h1.quiet t (by omega) j
      · rw [later t (by omega)]
        exact h2.quiet _ (by omega) j)
    h1.inNonempty h2.outNonempty
    (fun t ht => by
      by_cases c : t < T1
      · simp only [ite_eq_left c]
        exact h1.edgesOrdered t (by omega)
      · simp only [ite_eq_right c]
        exact h2.edgesOrdered _ (by omega))
    (fun g hg => by
      simp only [ite_eq_right (show ¬ T2 + T1 < T1 by omega), Nat.add_sub_cancel]
      exact h2.edgeFirst g hg)
    (fun g hg => by
      simp only [ite_eq_right (show ¬ T2 + T1 < T1 by omega), Nat.add_sub_cancel]
      exact h2.edgeLast g hg)
  refine ⟨eL, eR, s, fun L R b1 b2 t ht => ?_⟩
  refine keeps (fun _ => L) (fun _ => R) (fun _ _ => by dsimp only; omega) (fun _ _ => by dsimp only; omega)
    (fun t ht => ?_) (fun t ht => ?_) t ht
  · by_cases c : t < T1
    · simp only [ite_eq_left c]; exact (b1 t (by omega)).1
    · simp only [ite_eq_right c]; exact (b2 _ (by omega)).1
  · by_cases c : t < T1
    · simp only [ite_eq_left c]; exact (b1 t (by omega)).2
    · simp only [ite_eq_right c]; exact (b2 _ (by omega)).2

theorem frame_span_box {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (h : Span T eL eR inp out)
    (A B : List PlacedGlider)
    (hj : Free.Joined (A ++ inp ++ B)) (ho : Free.Apart 0 (A ++ inp ++ B))
    (hA : Free.Flies A) (hB : Free.Flies B)
    (hBj : Free.Joined B)
    (hAo : ∀ t, t ≤ T → Free.Apart 0 (A.map (advanceN t)))
    (hBo : ∀ t, t ≤ T → Free.Apart 0 (B.map (advanceN t)))
    (hAc : ∀ t, t ≤ T → ∀ a, A.getLast? = some a → (advanceN t a).hi + 2 ≤ eL t)
    (hBc : ∀ t, t ≤ T → ∀ b, B.head? = some b → eR t + 2 ≤ (advanceN t b).lo)
    (quiet : ∀ t, t ≤ T → ∀ j, spatial (evolve t (rowOf (A ++ inp ++ B))) j spatialF.length ≠ spatialF) :
    ∃ eL' eR', Span T eL' eR' (A ++ inp ++ B) (A.map (advanceN T) ++ out ++ B.map (advanceN T)) ∧
      ∀ L R, Box L R T eL eR → (∀ t, t ≤ T → ∀ a, A.head? = some a → L ≤ (advanceN t a).lo) →
        (∀ t, t ≤ T → ∀ b, B.getLast? = some b → (advanceN t b).hi ≤ R) → Box L R T eL' eR' := by
  obtain ⟨run, jn, ap, rows⟩ := frame h A B hj ho hA hB hAo (hBo T (Nat.le_refl _)) hAc hBc
  have inpNe := h.inNonempty
  have outNe := h.outNonempty
  have leftData : ∃ E : Nat → Int,
      (∀ t, t ≤ T → ∀ i, i < E t →
        evolve t (rowOf (A ++ inp ++ B)) i = etherRow (i + leftEther (A ++ inp ++ B) + 4 * t)) ∧
      (∀ t, t ≤ T → E t ≤ eL t) ∧
      (∀ g, (A.map (advanceN T) ++ out ++ B.map (advanceN T)).head? = some g → E T ≤ g.lo) ∧
      (∀ L, (∀ t, t ≤ T → L ≤ eL t) → (∀ t, t ≤ T → ∀ a, A.head? = some a → L ≤ (advanceN t a).lo) →
        ∀ t, t ≤ T → L ≤ E t) := by
    cases A with
    | nil =>
      refine ⟨eL, fun t ht i hi => ?_, fun _ _ => Int.le_refl _, fun g hg => ?_, fun _ h _ => h⟩
      · have ord := h.edgesOrdered t ht
        have e1 := (rows t ht i).2.1 (fun z hz => by cases hz) (fun b hb => by
          have := hBc t ht b hb; omega)
        rw [e1, (h.outside t ht i).1 hi]
        cases inp with
        | nil => exact absurd rfl inpNe
        | cons c il => rfl
      · cases out with
        | nil => exact absurd rfl outNe
        | cons o ol => exact h.edgeFirst g hg
    | cons a al =>
      obtain ⟨z, hz⟩ : ∃ z, (a :: al).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
      have az : ∀ t, t ≤ T → (advanceN t a).lo ≤ (advanceN t z).hi := by
        intro t ht
        have last : ((a :: al).map (advanceN t)).getLast? = some (advanceN t z) := by
          rw [List.getLast?_map, hz]; rfl
        have := apart_last (al.map (advanceN t)) (advanceN t a) (advanceN t z) (hAo t ht) last
        have := lo_hi (advanceN t a)
        omega
      refine ⟨fun t => (advanceN t a).lo, fun t ht i hi => ?_, fun t ht => ?_, fun g hg => ?_,
        fun _ _ h t ht => h t ht a rfl⟩
      · have hi : i < (advanceN t a).lo := hi
        have zc := hAc t ht z hz
        have := az t ht
        have e1 := (rows t ht i).1 z hz (by omega)
        have e2 : rowOf ((a :: al).map (advanceN t)) i = etherRow (i + (advanceN t a).leftPhase) :=
          Free.head_row _ _ _ _ hi
        rw [e1, e2]
        apply etherRow_congr
        have p := (Free.advanceN_sides t a).2
        show (i + (advanceN t a).leftPhase - (i + a.leftPhase + 4 * (t : Int))) % 14 = 0
        omega
      · have := hAc t ht z hz
        have := az t ht
        try dsimp only
        omega
      · have : advanceN T a = g := Option.some.inj hg
        subst this
        exact Int.le_refl _
  have rightData : ∃ E : Nat → Int,
      (∀ t, t ≤ T → ∀ i, E t ≤ i →
        evolve t (rowOf (A ++ inp ++ B)) i = etherRow (i + rightEther (A ++ inp ++ B) + 4 * t)) ∧
      (∀ t, t ≤ T → eR t ≤ E t) ∧
      (∀ g, (A.map (advanceN T) ++ out ++ B.map (advanceN T)).getLast? = some g → g.hi ≤ E T) ∧
      (∀ R, (∀ t, t ≤ T → eR t ≤ R) → (∀ t, t ≤ T → ∀ b, B.getLast? = some b → (advanceN t b).hi ≤ R) →
        ∀ t, t ≤ T → E t ≤ R) := by
    have suffix : ∀ (l s : List PlacedGlider), s ≠ [] → rightEther (l ++ s) = rightEther s := by
      intro l s ne
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.cons_append]
        cases hls : l ++ s with
        | nil => exact absurd (List.append_eq_nil_iff.mp hls).2 ne
        | cons b r =>
          rw [hls] at ih
          exact ih
    cases B with
    | nil =>
      refine ⟨eR, fun t ht i hi => ?_, fun _ _ => Int.le_refl _, fun g hg => ?_, fun _ h _ => h⟩
      · have ord := h.edgesOrdered t ht
        have e1 := (rows t ht i).2.1 (fun z hz => by
          have := hAc t ht z hz; omega) (fun b hb => by cases hb)
        rw [e1, (h.outside t ht i).2 hi, List.append_nil, suffix A inp inpNe]
      · rw [List.map_nil, List.append_nil, List.getLast?_append] at hg
        cases ho' : out.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp ho') outNe
        | some w =>
          rw [ho'] at hg
          have := Option.some.inj hg
          subst this
          exact h.edgeLast _ ho'
    | cons b bl =>
      obtain ⟨z, hz⟩ : ∃ z, (b :: bl).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
      have last : ∀ t, ((b :: bl).map (advanceN t)).getLast? = some (advanceN t z) := by
        intro t
        rw [List.getLast?_map, hz]; rfl
      have bz : ∀ t, t ≤ T → (advanceN t b).lo ≤ (advanceN t z).hi := by
        intro t ht
        have := apart_last (bl.map (advanceN t)) (advanceN t b) (advanceN t z) (hBo t ht) (last t)
        have := lo_hi (advanceN t b)
        omega
      refine ⟨fun t => (advanceN t z).hi, fun t ht i hi => ?_, fun t ht => ?_, fun g hg => ?_,
        fun _ _ h t ht => h t ht z hz⟩
      · have hi : (advanceN t z).hi ≤ i := hi
        have bc := hBc t ht b rfl
        have := bz t ht
        have e1 := (rows t ht i).2.2 b rfl (by omega)
        have e2 : rowOf ((b :: bl).map (advanceN t)) i =
            etherRow (i + rightEther ((b :: bl).map (advanceN t))) :=
          rowOf_ether (bl.map (advanceN t)) (advanceN t b) (advanceN t z) (last t) (hBo t ht)
            (Free.joined_advance t (b :: bl) hBj) i hi
        rw [e1, e2, suffix (A ++ inp) (b :: bl) (List.cons_ne_nil _ _)]
        apply etherRow_congr
        obtain ⟨w, w1, w2⟩ := rightEther_map (advanceN t) b bl
        have p := (Free.advanceN_sides t w).1
        rw [w1, w2]
        omega
      · have := hBc t ht b rfl
        have := bz t ht
        try dsimp only
        omega
      · rw [List.getLast?_append, last T] at hg
        have := Option.some.inj hg
        subst this
        exact Int.le_refl _
  obtain ⟨EL, l1, l2, l3, l4⟩ := leftData
  obtain ⟨ER, r1, r2, r3, r4⟩ := rightData
  obtain ⟨eL', eR', s, keeps⟩ := span_slowed (T := T) (eL := EL) (eR := ER) (inp := A ++ inp ++ B)
    (out := A.map (advanceN T) ++ out ++ B.map (advanceN T)) hj ho jn ap run
    (fun t ht i => ⟨l1 t ht i, r1 t ht i⟩) quiet (by simp [inpNe]) (by simp [outNe])
    (fun t ht => by
      have := l2 t ht
      have := r2 t ht
      have := h.edgesOrdered t ht
      omega) l3 r3
  refine ⟨eL', eR', s, fun L R box hL hR t ht => ?_⟩
  exact keeps (fun _ => L) (fun _ => R) (fun _ _ => by dsimp only; omega) (fun _ _ => by dsimp only; omega)
    (l4 L (fun t ht => (box t ht).1) hL) (r4 R (fun t ht => (box t ht).2) hR) t ht

theorem frame_span {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (h : Span T eL eR inp out)
    (A B : List PlacedGlider)
    (hj : Free.Joined (A ++ inp ++ B)) (ho : Free.Apart 0 (A ++ inp ++ B))
    (hA : Free.Flies A) (hB : Free.Flies B)
    (hBj : Free.Joined B)
    (hAo : ∀ t, t ≤ T → Free.Apart 0 (A.map (advanceN t)))
    (hBo : ∀ t, t ≤ T → Free.Apart 0 (B.map (advanceN t)))
    (hAc : ∀ t, t ≤ T → ∀ a, A.getLast? = some a → (advanceN t a).hi + 2 ≤ eL t)
    (hBc : ∀ t, t ≤ T → ∀ b, B.head? = some b → eR t + 2 ≤ (advanceN t b).lo)
    (quiet : ∀ t, t ≤ T → ∀ j, spatial (evolve t (rowOf (A ++ inp ++ B))) j spatialF.length ≠ spatialF) :
    ∃ eL' eR', Span T eL' eR' (A ++ inp ++ B) (A.map (advanceN T) ++ out ++ B.map (advanceN T)) := by
  obtain ⟨eL', eR', s, _⟩ := frame_span_box h A B hj ho hA hB hBj hAo hBo hAc hBc quiet
  exact ⟨eL', eR', s⟩

end Rule110
