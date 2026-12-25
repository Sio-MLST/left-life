import Rule110.Collisions.Instances
import Rule110.Ether.Free
import Rule110.Ether.PairClass
import Rule110.Rule.Translation

namespace Rule110

def kindPeriod (k : GliderKind) : Int × Int := (upOf k.returns.T k.returns.d, overOf k.returns.d)

def HasReading (k : GliderKind) : Prop := (sideRows k).isSome ∨ (sideCols k).isSome

def Reads (a b : PlacedGlider) (w : Int × Int) : Prop :=
  ((sideRows a.kind).isSome ∧ (sideRows b.kind).isSome → upBetween 0 a b = some w.1) ∧
  ((sideCols a.kind).isSome ∧ (sideCols b.kind).isSome → overBetween a b = some w.2)

namespace Meeting

open Free

theorem combine {t x s y r z a b : Int} (h : OnLattice t x) (h1 : OnLattice s y) (h2 : OnLattice r z)
    (hu : upOf t x = a * upOf s y + b * upOf r z) (ho : overOf x = a * overOf y + b * overOf z) :
    t = a * s + b * r ∧ x = a * y + b * z := by
  have l : ∀ t x : Int, OnLattice t x → t = 3 * overOf x - 7 * upOf t x ∧ x = 2 * overOf x := by
    intro t x h
    have := lattice_decomp h
    omega
  obtain ⟨d1, d2⟩ := l t x h
  obtain ⟨p1, p2⟩ := l s y h1
  obtain ⟨q1, q2⟩ := l r z h2
  constructor
  · rw [d1, hu, ho]
    conv => rhs; rw [p1, q1]
    simp only [Int.mul_add, Int.mul_sub]
    rw [Int.mul_left_comm a 3, Int.mul_left_comm a 7, Int.mul_left_comm b 3, Int.mul_left_comm b 7]
    omega
  · rw [d2, ho]
    conv => rhs; rw [p2, q2]
    rw [Int.mul_add, Int.mul_left_comm a 2, Int.mul_left_comm b 2]

theorem up_read (p q : PlacedGlider) (x y : Int × Int) (u : Int) (hx : sideRows p.kind = some x)
    (hy : sideRows q.kind = some y) (h : upBetween 0 p q = some u) :
    14 * u = (3 * q.d - 2 * (0 - (q.t : Int)) + y.1) - (3 * p.d - 2 * (0 - (p.t : Int)) + x.2) := by
  have A : p.upKey 0 true = some (3 * p.d - 2 * (0 - (p.t : Int)) + x.2) := by
    unfold PlacedGlider.upKey; rw [hx]; rfl
  have B : q.upKey 0 false = some (3 * q.d - 2 * (0 - (q.t : Int)) + y.1) := by
    unfold PlacedGlider.upKey; rw [hy]; rfl
  unfold upBetween at h
  rw [A, B] at h
  generalize 3 * p.d - 2 * (0 - (p.t : Int)) + x.2 = k at h ⊢
  generalize 3 * q.d - 2 * (0 - (q.t : Int)) + y.1 = l at h ⊢
  replace h : (if (l - k) % 14 = 0 then some ((l - k) / 14) else none) = some u := h
  split at h
  · have := Option.some.inj h; omega
  · cases h

theorem over_read (p q : PlacedGlider) (x y : Int × Int) (o : Int) (hx : sideCols p.kind = some x)
    (hy : sideCols q.kind = some y) (h : overBetween p q = some o) :
    2 * o = (q.d + y.1) - (p.d + x.2) := by
  have A : p.col true = some (p.d + x.2) := by unfold PlacedGlider.col; rw [hx]; rfl
  have B : q.col false = some (q.d + y.1) := by unfold PlacedGlider.col; rw [hy]; rfl
  unfold overBetween at h
  rw [A, B] at h
  generalize p.d + x.2 = k at h ⊢
  generalize q.d + y.1 = l at h ⊢
  replace h : (if (l - k) % 2 = 0 then some (overOf (l - k)) else none) = some o := h
  split at h
  · have := Option.some.inj h; unfold overOf at this; omega
  · cases h

theorem reading_kinds (k : GliderKind) (h : HasReading k) :
    (kindPeriod k = (0, 1) ∧ (sideRows k).isSome) ∨ (kindPeriod k = (-1, 0) ∧ (sideCols k).isSome) ∨
      ((sideRows k).isSome ∧ (sideCols k).isSome) := by
  cases k
  case A => exact Or.inl ⟨rfl, h.resolve_right (by simp [sideCols])⟩
  case A2 => exact Or.inl ⟨rfl, h.resolve_right (by simp [sideCols])⟩
  case A3 => exact Or.inl ⟨rfl, h.resolve_right (by simp [sideCols])⟩
  case A4 => exact Or.inl ⟨rfl, h.resolve_right (by simp [sideCols])⟩
  case C2 => exact Or.inr (Or.inl ⟨rfl, h.resolve_left (by simp [sideRows])⟩)
  case Ebar => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  case E => exact Or.inr (Or.inr (by simpa [HasReading, sideRows, sideCols] using h))
  case E2 => exact Or.inr (Or.inr (by simpa [HasReading, sideRows, sideCols] using h))
  case E4 => exact Or.inr (Or.inr (by simpa [HasReading, sideRows, sideCols] using h))
  case E5 => exact Or.inr (Or.inr (by simpa [HasReading, sideRows, sideCols] using h))
  all_goals simp [HasReading, sideRows, sideCols] at h

theorem worldlines_of_diff (a b a' b' : PlacedGlider) (ha : HasReading a.kind) (hb : HasReading b.kind)
    (w w' : Int × Int)
    (hD : OnLattice (((a'.t : Int) - b'.t) - ((a.t : Int) - b.t)) ((b'.d - a'.d) - (b.d - a.d)))
    (up : (sideRows a.kind).isSome → (sideRows b.kind).isSome →
      upOf (((a'.t : Int) - b'.t) - ((a.t : Int) - b.t)) ((b'.d - a'.d) - (b.d - a.d)) = w'.1 - w.1)
    (over : (sideCols a.kind).isSome → (sideCols b.kind).isSome →
      overOf ((b'.d - a'.d) - (b.d - a.d)) = w'.2 - w.2)
    (s : SamePair (kindPeriod a.kind) (kindPeriod b.kind) w w') :
    ∃ j k : Int,
      ((a'.t : Int) - b'.t) - ((a.t : Int) - b.t) = k * (b.kind.returns.T : Int) - j * (a.kind.returns.T : Int) ∧
      (b'.d - a'.d) - (b.d - a.d) = k * b.kind.returns.d - j * a.kind.returns.d := by
  have hP : ∀ k : GliderKind, OnLattice (k.returns.T : Int) k.returns.d := by
    intro k
    have := period_phase k
    unfold OnLattice
    omega
  have key : ∃ x y : Int,
      upOf (((a'.t : Int) - b'.t) - ((a.t : Int) - b.t)) ((b'.d - a'.d) - (b.d - a.d)) =
        x * (kindPeriod a.kind).1 + y * (kindPeriod b.kind).1 ∧
      overOf ((b'.d - a'.d) - (b.d - a.d)) = x * (kindPeriod a.kind).2 + y * (kindPeriod b.kind).2 := by
    obtain ⟨α, β, s1, s2⟩ := s
    generalize upOf (((a'.t : Int) - b'.t) - ((a.t : Int) - b.t)) ((b'.d - a'.d) - (b.d - a.d)) = u at up ⊢
    generalize overOf ((b'.d - a'.d) - (b.d - a.d)) = o at over ⊢
    rcases reading_kinds _ ha with ⟨pa, ra⟩ | ⟨pa, ca⟩ | ⟨ra, ca⟩ <;>
      rcases reading_kinds _ hb with ⟨pb, rb⟩ | ⟨pb, cb⟩ | ⟨rb, cb⟩
    · have := up ra rb
      rw [pa, pb] at s1 ⊢
      refine ⟨o, 0, ?_, ?_⟩ <;> simp only [Int.mul_zero, Int.mul_one, Int.add_zero] at s1 ⊢ <;> omega
    · rw [pa, pb]
      refine ⟨o, -u, ?_, ?_⟩ <;>
        simp only [Int.mul_zero, Int.mul_one, Int.mul_neg, Int.neg_neg, Int.add_zero, Int.zero_add] <;> omega
    · have := up ra rb
      rw [pa] at s1 ⊢
      refine ⟨o - β * (kindPeriod b.kind).2, β, ?_, ?_⟩ <;>
        simp only [Int.mul_zero, Int.mul_one, Int.zero_add] at s1 ⊢ <;> omega
    · rw [pa, pb]
      refine ⟨-u, o, ?_, ?_⟩ <;>
        simp only [Int.mul_zero, Int.mul_one, Int.mul_neg, Int.neg_neg, Int.add_zero, Int.zero_add] <;> omega
    · have := over ca cb
      rw [pa, pb] at s2 ⊢
      refine ⟨-u, 0, ?_, ?_⟩ <;>
        simp only [Int.mul_zero, Int.mul_one, Int.mul_neg, Int.neg_neg, Int.add_zero] at s2 ⊢ <;> omega
    · have := over ca cb
      rw [pa] at s2 ⊢
      refine ⟨β * (kindPeriod b.kind).1 - u, β, ?_, ?_⟩ <;>
        simp only [Int.mul_zero, Int.mul_one, Int.mul_neg, Int.zero_add] at s2 ⊢ <;> omega
    · have := up ra rb
      rw [pb] at s1 ⊢
      refine ⟨α, o - α * (kindPeriod a.kind).2, ?_, ?_⟩ <;>
        simp only [Int.mul_zero, Int.mul_one, Int.add_zero] at s1 ⊢ <;> omega
    · have := over ca cb
      rw [pb] at s2 ⊢
      refine ⟨α, α * (kindPeriod a.kind).1 - u, ?_, ?_⟩ <;>
        simp only [Int.mul_zero, Int.mul_one, Int.mul_neg, Int.add_zero] at s2 ⊢ <;> omega
    · have := up ra rb
      have := over ca cb
      exact ⟨α, β, by omega, by omega⟩
  obtain ⟨x, y, k1, k2⟩ := key
  obtain ⟨e1, e2⟩ := combine hD (hP a.kind) (hP b.kind) k1 k2
  refine ⟨-x, y, ?_, ?_⟩ <;> rw [Int.neg_mul] <;> omega

theorem same_worldlines (a b a' b' : PlacedGlider) (hka : a'.kind = a.kind) (hkb : b'.kind = b.kind)
    (ha : HasReading a.kind) (hb : HasReading b.kind)
    (hph : (a.rightPhase - b.leftPhase) % 14 = 0) (hph' : (a'.rightPhase - b'.leftPhase) % 14 = 0)
    (w w' : Int × Int) (r : Reads a b w) (r' : Reads a' b' w')
    (s : SamePair (kindPeriod a.kind) (kindPeriod b.kind) w w') :
    ∃ j k : Int,
      ((a'.t : Int) - b'.t) - ((a.t : Int) - b.t) = k * (b.kind.returns.T : Int) - j * (a.kind.returns.T : Int) ∧
      (b'.d - a'.d) - (b.d - a.d) = k * b.kind.returns.d - j * a.kind.returns.d := by
  have hD : OnLattice (((a'.t : Int) - b'.t) - ((a.t : Int) - b.t)) ((b'.d - a'.d) - (b.d - a.d)) := by
    unfold PlacedGlider.rightPhase PlacedGlider.leftPhase at hph hph'
    rw [hka, hkb] at hph'
    unfold OnLattice
    omega
  have up : (sideRows a.kind).isSome → (sideRows b.kind).isSome →
      upOf (((a'.t : Int) - b'.t) - ((a.t : Int) - b.t)) ((b'.d - a'.d) - (b.d - a.d)) = w'.1 - w.1 := by
    intro x y
    have h1 := r.1 ⟨x, y⟩
    have h2 := r'.1 ⟨by rw [hka]; exact x, by rw [hkb]; exact y⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp x
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp y
    have e1 := up_read a b p q _ hp hq h1
    have e2 := up_read a' b' p q _ (by rw [hka]; exact hp) (by rw [hkb]; exact hq) h2
    unfold upOf
    omega
  have over : (sideCols a.kind).isSome → (sideCols b.kind).isSome →
      overOf ((b'.d - a'.d) - (b.d - a.d)) = w'.2 - w.2 := by
    intro x y
    have h1 := r.2 ⟨x, y⟩
    have h2 := r'.2 ⟨by rw [hka]; exact x, by rw [hkb]; exact y⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp x
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp y
    have e1 := over_read a b p q _ hp hq h1
    have e2 := over_read a' b' p q _ (by rw [hka]; exact hp) (by rw [hkb]; exact hq) h2
    unfold overOf
    omega
  exact worldlines_of_diff a b a' b' ha hb w w' hD up over s

def slide (X : Int) (p : PlacedGlider) : PlacedGlider := { p with d := p.d + X }

theorem glider_ext (p q : PlacedGlider) (hk : p.kind = q.kind) (ht : p.t = q.t) (hd : p.d = q.d) : p = q := by
  obtain ⟨k, t, h, d⟩ := p
  obtain ⟨k', t', h', d'⟩ := q
  simp only at hk ht hd
  subst hk ht hd
  rfl

theorem same_later (p p' : PlacedGlider) (hk : p'.kind = p.kind) (n m : Nat) (j X : Int)
    (ht : (p.t : Int) + n = p'.t + m + (p.kind.returns.T : Int) * j)
    (hd : p.d + p.kind.returns.d * j = p'.d + X) : advanceN n p = slide X (advanceN m p') := by
  obtain ⟨a1, a2, a3⟩ := advanceN_spec n p
  obtain ⟨b1, b2, b3⟩ := advanceN_spec m p'
  rw [hk] at b1 b2 b3
  have hT := p.kind.returns.pos
  have e1 : (((p.t + n) % p.kind.returns.T : Nat) : Int) = (((p'.t + m) % p.kind.returns.T : Nat) : Int) := by
    push_cast
    rw [show (p.t : Int) + n = ((p'.t : Int) + m) + (p.kind.returns.T : Int) * j by omega,
      Int.add_mul_emod_self_left]
  have e2 : (((p.t + n) / p.kind.returns.T : Nat) : Int) = (((p'.t + m) / p.kind.returns.T : Nat) : Int) + j := by
    push_cast
    rw [show (p.t : Int) + n = ((p'.t : Int) + m) + (p.kind.returns.T : Int) * j by omega,
      Int.add_mul_ediv_left _ _ (show (p.kind.returns.T : Int) ≠ 0 by omega)]
  refine glider_ext _ _ (a1.trans b1.symm) ?_ ?_
  · show (advanceN n p).t = (advanceN m p').t
    rw [a2, b2]
    exact Int.ofNat.inj e1
  · show (advanceN n p).d = (advanceN m p').d + X
    rw [a3, b3, e2, Int.mul_add]
    omega

theorem pair_slide (X : Int) (a b : PlacedGlider) (hab : a.hi ≤ b.lo)
    (hph : (a.rightPhase - b.leftPhase) % 14 = 0) :
    Crossing.row (slide X a).leftPhase [slide X a, slide X b] = shiftRow (Crossing.row a.leftPhase [a, b]) X := by
  have hrow : ∀ p : PlacedGlider, (slide X p).row = shiftRow p.row X := by
    intro p
    funext i
    show p.kind.gdef.rowAt p.t (i - (p.d + X)) = p.kind.gdef.rowAt p.t (i - X - p.d)
    congr 1; omega
  have lo : ∀ p : PlacedGlider, (slide X p).lo = p.lo + X := by
    intro p
    show p.d + X + p.entry.1 = p.d + p.entry.1 + X
    omega
  have hi : ∀ p : PlacedGlider, (slide X p).hi = p.hi + X := by
    intro p
    show p.d + X + p.entry.1 + p.entry.2.2 = p.d + p.entry.1 + p.entry.2.2 + X
    omega
  have hph' : ((slide X a).rightPhase - (slide X b).leftPhase) % 14 = 0 := by
    unfold PlacedGlider.rightPhase PlacedGlider.leftPhase at hph ⊢
    simp only [slide]
    omega
  have la := lo b
  have ha := hi a
  funext i
  show _ = Crossing.row a.leftPhase [a, b] (i - X)
  by_cases h : i < b.lo + X
  · rw [cons_left _ _ [] i (by omega), cons_left a b [] (i - X) (by omega), hrow]
    rfl
  · rw [cons_right _ _ [] (by omega) hph' i (by omega), cons_right a b [] hab hph (i - X) (by omega), one_row, one_row, hrow]
    rfl

end Meeting

open Free Meeting in
theorem meeting_class : ∃ room : Int, ∀ a b a' b' : PlacedGlider,
    a'.kind = a.kind → b'.kind = b.kind → HasReading a.kind → HasReading b.kind →
    (a.rightPhase - b.leftPhase) % 14 = 0 → (a'.rightPhase - b'.leftPhase) % 14 = 0 →
    a.hi + room ≤ b.lo → a'.hi + room ≤ b'.lo →
    ∀ w w' : Int × Int, Reads a b w → Reads a' b' w' → SamePair (kindPeriod a.kind) (kindPeriod b.kind) w w' →
    ∃ n m : Nat, ∃ d : Int, (n = 0 ∨ m = 0) ∧
      evolve n (Crossing.row a.leftPhase [a, b]) = shiftRow (evolve m (Crossing.row a'.leftPhase [a', b'])) d := by
  obtain ⟨room, hroom, chain⟩ := chain_evolve
  refine ⟨room, ?_⟩
  intro a b a' b' hka hkb ha hb hph hph' g g' w w' r r' s
  obtain ⟨j, k, e1, e2⟩ := same_worldlines a b a' b' hka hkb ha hb hph hph' w w' r r' s
  generalize hτ : (a'.t : Int) + (a.kind.returns.T : Int) * j - a.t = τ
  obtain ⟨n, m, hnm, h0⟩ : ∃ n m : Nat, (n : Int) - m = τ ∧ (n = 0 ∨ m = 0) :=
    ⟨τ.toNat, (-τ).toNat, by omega, by omega⟩
  generalize hX : a.d + a.kind.returns.d * j - a'.d = X
  have ea : advanceN n a = slide X (advanceN m a') := same_later a a' hka n m j X (by omega) (by omega)
  have eb : advanceN n b = slide X (advanceN m b') := by
    refine same_later b b' hkb n m k X ?_ ?_
    · rw [Int.mul_comm (b.kind.returns.T : Int)]
      rw [Int.mul_comm (a.kind.returns.T : Int)] at hτ
      omega
    · rw [Int.mul_comm b.kind.returns.d]
      rw [Int.mul_comm a.kind.returns.d] at hX
      omega
  have lo : ∀ p : PlacedGlider, (slide X p).lo = p.lo + X := by
    intro p
    show p.d + X + p.entry.1 = p.d + p.entry.1 + X
    omega
  have hi : ∀ p : PlacedGlider, (slide X p).hi = p.hi + X := by
    intro p
    show p.d + X + p.entry.1 + p.entry.2.2 = p.d + p.entry.1 + p.entry.2.2 + X
    omega
  have shifted : (advanceN n b).lo - (advanceN n a).hi = (advanceN m b').lo - (advanceN m a').hi := by
    rw [ea, eb, lo, hi]; omega
  have gn : (advanceN n a).hi + room ≤ (advanceN n b).lo := by
    rcases h0 with h0 | h0
    · subst h0; exact g
    · have z1 : advanceN m a' = a' := by rw [h0]; rfl
      have z2 : advanceN m b' = b' := by rw [h0]; rfl
      rw [z1, z2] at shifted
      omega
  have gm : (advanceN m a').hi + room ≤ (advanceN m b').lo := by omega
  have run : ∀ (a b : PlacedGlider) (n : Nat), (a.rightPhase - b.leftPhase) % 14 = 0 →
      a.hi + room ≤ b.lo → (advanceN n a).hi + room ≤ (advanceN n b).lo →
      evolve n (Crossing.row a.leftPhase [a, b]) =
        Crossing.row (advanceN n a).leftPhase [advanceN n a, advanceN n b] :=
    fun a b n hph g gn => chain n a [b] ⟨hph, trivial⟩ ⟨g, trivial⟩ ⟨gn, trivial⟩
  refine ⟨n, m, X, h0, ?_⟩
  rw [run a b n hph g gn, run a' b' m hph' g' gm, ea, eb]
  refine pair_slide X _ _ ?_ (pair_phase m a' b' hph')
  omega

end Rule110
