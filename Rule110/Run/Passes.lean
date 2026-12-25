import Rule110.Run.Frame
import Rule110.Run.Quiet
import Rule110.Run.Reach

namespace Rule110

namespace Passes

open Free

def moved (n : Nat) (X : Int) (g : PlacedGlider) : PlacedGlider := Meeting.slide X (advanceN n g)

def Spaced : List PlacedGlider → Prop
  | [] => True
  | [a] => a.kind = .C2
  | a :: b :: l => a.kind = .C2 ∧ C2Apart a b ∧ Spaced (b :: l)

def Behind (e b : PlacedGlider) : Prop := ∀ t, (advanceN t e).hi + 8 ≤ (advanceN t b).lo

def crossed (b : Nat) (Z : Int) : Nat → PlacedGlider → PlacedGlider
  | 0, e => e
  | n + 1, e => crossed b Z n (moved b Z e)

structure C2Tile (c e : PlacedGlider) (T : Nat) (eL eR : Nat → Int) (a : Nat) (Y : Int) (b : Nat) (Z : Int)
    (d : Int) (m0 : Nat) : Prop where
  ck : c.kind = .C2
  ek : e.kind = .Ebar
  over : Over c e 3
  clear : ∀ k, k ≤ Free.period c e → 4 ≤ Free.gap c e k
  flies : FliesFor m0 [c, e]
  late : ∀ m, m0 < m → Free.gap c e m < d
  short : m0 ≤ T
  meet : Meeting T eL eR [c, e] [advanceN T (moved b Z e), advanceN T (moved a Y c)]
  outE : OverAt (moved b Z e) c false 3
  newC : OverAt e (moved a Y c) true 0
  left : ∀ g, g.kind = .C2 → C2Apart g c → ∀ t, t ≤ T → (advanceN t g).hi + 2 ≤ eL t
  right : ∀ g, g.kind = .C2 → C2Apart (moved a Y c) g → ∀ m, m ≤ m0 →
    (advanceN m e).hi + 8 ≤ (advanceN m g).lo → ∀ t, m ≤ t → t ≤ T → eR t + 2 ≤ (advanceN t g).lo
  room : ∀ g, g.kind = .C2 → C2Apart g c → (advanceN T g).hi + d ≤ (advanceN T (moved b Z e)).lo
  behind : Behind (advanceN T (moved b Z e)) (advanceN T (moved a Y c))
  quietLeft : ∀ g, g.kind = .C2 → C2Apart g c → ∀ m, m ≤ m0 → ∀ t, t ≤ T - m → ∀ j,
    spatial (evolve t (rowOf ([g, c, e].map (advanceN m)))) j spatialF.length ≠ spatialF
  quietRight : ∀ g, g.kind = .C2 → C2Apart (moved a Y c) g → ∀ m, m ≤ m0 →
    (advanceN m e).hi + 8 ≤ (advanceN m g).lo → ∀ t, t ≤ T - m → ∀ j,
    spatial (evolve t (rowOf ([c, e, g].map (advanceN m)))) j spatialF.length ≠ spatialF
  wide : ∀ t, t ≤ T → eL t + 9 ≤ eR t

structure Passing (a : Nat) (Y : Int) (d : Int) (left : List PlacedGlider) (e : PlacedGlider)
    (right : List PlacedGlider) : Prop where
  leftSpaced : Spaced left
  rightSpaced : Spaced right
  ebar : e.kind = .Ebar
  joined : Free.Joined (left ++ e :: right)
  apart : Free.Apart 0 (left ++ e :: right)
  near : ∀ c, left.getLast? = some c → Over c e 3 ∧ c.hi + d ≤ e.lo
  far : ∀ b, right.head? = some b → Behind e b
  junction : ∀ c b, left.getLast? = some c → right.head? = some b → C2Apart (moved a Y c) b

theorem c2_d (p : PlacedGlider) (h : p.kind = .C2) (n : Nat) : (advanceN n p).d = p.d := by
  have z : GliderKind.C2.returns.d = 0 := by decide +kernel
  rw [(advanceN_spec n p).2.2, h, z, Int.zero_mul, Int.add_zero]

theorem ebar_d (p : PlacedGlider) (h : p.kind = .Ebar) (n : Nat) : ∃ q : Int, (advanceN n p).d = p.d - 8 * q := by
  have z : GliderKind.Ebar.returns.d = -8 := by decide +kernel
  refine ⟨(((p.t + n) / p.kind.returns.T : Nat) : Int), ?_⟩
  rw [(advanceN_spec n p).2.2]
  generalize (((p.t + n) / p.kind.returns.T : Nat) : Int) = q
  rw [h, z]
  omega

theorem c2_period (p : PlacedGlider) (h : p.kind = .C2) (k : Nat) : advanceN (7 * k) p = p := by
  have z : p.kind.returns.T = 7 := by rw [h]; decide +kernel
  have s := advanceN_spec (7 * k) p
  refine Meeting.glider_ext _ _ s.1 ?_ (c2_d p h _)
  have pt := p.ht
  rw [s.2.1, z, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem kind_moved (n : Nat) (X : Int) (p : PlacedGlider) : (moved n X p).kind = p.kind := (advanceN_spec n p).1

theorem over_cols (p q : PlacedGlider) (x y : Int × Int) (hp : sideCols p.kind = some x)
    (hq : sideCols q.kind = some y) :
    overBetween p q = if (q.d + y.1 - (p.d + x.2)) % 2 = 0 then some (overOf (q.d + y.1 - (p.d + x.2))) else none := by
  unfold overBetween PlacedGlider.col
  rw [hp, hq]
  rfl

theorem cols_C2 (p : PlacedGlider) (h : p.kind = .C2) : sideCols p.kind = some (c2ColLeft, c2ColRight) := by
  rw [h]; rfl

theorem cols_Ebar (p : PlacedGlider) (h : p.kind = .Ebar) : sideCols p.kind = some (ebarColLeft, ebarColRight) := by
  rw [h]; rfl

theorem over_iff (p q : PlacedGlider) (x y : Int × Int) (hp : sideCols p.kind = some x)
    (hq : sideCols q.kind = some y) (r : Int) :
    Over p q r ↔ (q.d + y.1 - (p.d + x.2)) % 2 = 0 ∧ overOf (q.d + y.1 - (p.d + x.2)) % 4 = r := by
  unfold Over
  rw [over_cols p q x y hp hq]
  constructor
  · rintro ⟨o, ho, hr⟩
    split at ho
    · have := Option.some.inj ho
      exact ⟨by assumption, by omega⟩
    · cases ho
  · rintro ⟨h2, hr⟩
    exact ⟨_, ite_eq_left h2, hr⟩

theorem overAt_iff (p q : PlacedGlider) (x y : Int × Int) (hp : sideCols p.kind = some x)
    (hq : sideCols q.kind = some y) (right : Bool) (r : Int) :
    OverAt p q right r ↔
      (q.d + (if right then y.2 else y.1) - (p.d + (if right then x.2 else x.1))) % 2 = 0 ∧
      overOf (q.d + (if right then y.2 else y.1) - (p.d + (if right then x.2 else x.1))) % 4 = r := by
  have A : p.col right = some (p.d + (if right then x.2 else x.1)) := by unfold PlacedGlider.col; rw [hp]; rfl
  have B : q.col right = some (q.d + (if right then y.2 else y.1)) := by unfold PlacedGlider.col; rw [hq]; rfl
  unfold OverAt
  rw [A, B]
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    cases hu
    cases hv
    exact h
  · intro h
    exact ⟨_, _, rfl, rfl, h⟩

theorem over_moved (p q : PlacedGlider) (hp : p.kind = .C2) (hq : q.kind = .C2) (i j : Nat) (X : Int) :
    overBetween (moved i X p) (moved j X q) = overBetween p q := by
  have kp : (moved i X p).kind = .C2 := (kind_moved _ _ _).trans hp
  have kq : (moved j X q).kind = .C2 := (kind_moved _ _ _).trans hq
  rw [over_cols _ _ _ _ (cols_C2 _ kp) (cols_C2 _ kq), over_cols _ _ _ _ (cols_C2 _ hp) (cols_C2 _ hq)]
  have md : ∀ (n : Nat) (g : PlacedGlider), (moved n X g).d = (advanceN n g).d + X := fun _ _ => rfl
  have dp : (moved i X p).d = p.d + X := by rw [md, c2_d p hp]
  have dq : (moved j X q).d = q.d + X := by rw [md, c2_d q hq]
  have e : (moved j X q).d + c2ColLeft - ((moved i X p).d + c2ColRight) = q.d + c2ColLeft - (p.d + c2ColRight) := by
    generalize c2ColLeft = u
    generalize c2ColRight = v
    omega
  simp only [e]

theorem c2apart_moved (p q : PlacedGlider) (hp : p.kind = .C2) (hq : q.kind = .C2) (n : Nat) (X : Int)
    (h : C2Apart p q) : C2Apart (moved n X p) (moved n X q) := by
  obtain ⟨j, o, ho, h10, h4⟩ := h
  refine ⟨?_, o, ?_, h10, h4⟩
  · exact joined_slide X _ (joined_advance n _ j)
  · rw [over_moved p q hp hq]
    exact ho

theorem slide_zero (p : PlacedGlider) : Meeting.slide 0 p = p :=
  Meeting.glider_ext _ _ rfl rfl (show p.d + 0 = p.d by omega)

theorem moved_zero (n : Nat) (p : PlacedGlider) : moved n 0 p = advanceN n p := slide_zero _

theorem moved_advanceN (a : Nat) (Y : Int) (n : Nat) (g : PlacedGlider) :
    advanceN n (moved a Y g) = moved a Y (advanceN n g) := by
  unfold moved
  rw [advanceN_slide, ← advanceN_plus, ← advanceN_plus, Nat.add_comm n a]

theorem moved_slide (a : Nat) (Y X : Int) (g : PlacedGlider) :
    moved a Y (Meeting.slide X g) = Meeting.slide X (moved a Y g) := by
  unfold moved
  rw [advanceN_slide]
  refine Meeting.glider_ext _ _ rfl rfl ?_
  show (advanceN a g).d + X + Y = (advanceN a g).d + Y + X
  omega

theorem moved_after (a : Nat) (Y X : Int) (m T : Nat) (hm : m ≤ T) (g : PlacedGlider) :
    advanceN (T - m) (moved a Y (Meeting.slide X (advanceN m g))) =
      Meeting.slide X (advanceN T (moved a Y g)) := by
  rw [moved_slide, ← moved_advanceN, advanceN_slide, ← advanceN_plus, show T - m + m = T by omega]

theorem crossed_advanceN (b : Nat) (Z : Int) (s : Nat) :
    ∀ (n : Nat) (e : PlacedGlider), advanceN s (crossed b Z n e) = crossed b Z n (advanceN s e)
  | 0, _ => rfl
  | n + 1, e => by
    show advanceN s (crossed b Z n (moved b Z e)) = crossed b Z n (moved b Z (advanceN s e))
    rw [crossed_advanceN b Z s n, moved_advanceN]

theorem c2_room (p q : PlacedGlider) (hp : p.kind = .C2) (hq : q.kind = .C2) (o : Int)
    (h : overBetween p q = some o) (ho : 10 ≤ o) : p.hi + 13 ≤ q.lo := by
  have K : ∀ s t : Fin GliderKind.C2.returns.T,
      (⟨.C2, s.val, s.isLt, 0⟩ : PlacedGlider).hi + 13 + c2ColLeft ≤
        (⟨.C2, t.val, t.isLt, 0⟩ : PlacedGlider).lo + 20 + c2ColRight := by
    decide +kernel
  have far : 20 ≤ q.d + c2ColLeft - (p.d + c2ColRight) := by
    rw [over_cols _ _ _ _ (cols_C2 _ hp) (cols_C2 _ hq)] at h
    split at h
    · have := Option.some.inj h
      unfold overOf at this
      dsimp only at this
      omega
    · cases h
  obtain ⟨pk, pt, pht, pd⟩ := p
  obtain ⟨qk, qt, qht, qd⟩ := q
  simp only at hp hq far
  subst hp hq
  have k : (⟨.C2, pt, pht, 0⟩ : PlacedGlider).hi + 13 + c2ColLeft ≤
      (⟨.C2, qt, qht, 0⟩ : PlacedGlider).lo + 20 + c2ColRight := K ⟨pt, pht⟩ ⟨qt, qht⟩
  have sp : (⟨.C2, pt, pht, pd⟩ : PlacedGlider) = moveBy pd ⟨.C2, pt, pht, 0⟩ :=
    Meeting.glider_ext _ _ rfl rfl (show pd = 0 + pd by omega)
  have sq : (⟨.C2, qt, qht, qd⟩ : PlacedGlider) = moveBy qd ⟨.C2, qt, qht, 0⟩ :=
    Meeting.glider_ext _ _ rfl rfl (show qd = 0 + qd by omega)
  rw [sp, sq, moveBy_hi, moveBy_lo]
  omega

theorem spaced_head (a : PlacedGlider) (l : List PlacedGlider) (h : Spaced (a :: l)) : a.kind = .C2 := by
  cases l with
  | nil => exact h
  | cons b l => exact h.1

theorem spaced_widening : ∀ l : List PlacedGlider, Spaced l → Free.Widening 4 l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    have ka : a.kind = .C2 := h.1
    have kb : b.kind = .C2 := spaced_head b l h.2.2
    obtain ⟨_, o, ho, h10, _⟩ := h.2.1
    refine ⟨⟨?_, fun r _ => ?_⟩, spaced_widening (b :: l) h.2.2⟩
    · unfold Free.widening
      rw [ka, kb]
      decide +kernel
    · have ka' : (advanceN r a).kind = .C2 := (advanceN_spec r a).1.trans ka
      have kb' : (advanceN r b).kind = .C2 := (advanceN_spec r b).1.trans kb
      have e := over_moved a b ka kb r r 0
      rw [moved_zero, moved_zero] at e
      have := c2_room _ _ ka' kb' o (e.trans ho) h10
      unfold Free.gap
      omega

theorem spaced_joined : ∀ l : List PlacedGlider, Spaced l → Free.Joined l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: l, h => ⟨h.2.1.1.1, spaced_joined (b :: l) h.2.2⟩

theorem apart_zero : ∀ l : List PlacedGlider, Free.Apart 4 l → Free.Apart 0 l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => ⟨by have : a.hi + 4 ≤ b.lo := h.1; omega, apart_zero (b :: l) h.2⟩

theorem spaced_apart (t : Nat) (l : List PlacedGlider) (h : Spaced l) : Free.Apart 0 (l.map (advanceN t)) :=
  apart_zero _ (Free.apart_widening 4 t l (spaced_widening l h))

theorem widening_flies (l : List PlacedGlider) (j : Free.Joined l) (w : Free.Widening 4 l) : Free.Flies l := by
  cases l with
  | nil => trivial
  | cons a l => exact fun n => Free.flight_widening n a l j w

theorem spaced_flies (l : List PlacedGlider) (h : Spaced l) : Free.Flies l :=
  widening_flies l (spaced_joined l h) (spaced_widening l h)

theorem spaced_map (n : Nat) (X : Int) : ∀ l : List PlacedGlider, Spaced l → Spaced (l.map (moved n X))
  | [], _ => trivial
  | [a], h => (kind_moved n X a).trans h
  | a :: b :: l, h =>
    ⟨(kind_moved n X a).trans h.1, c2apart_moved a b h.1 (spaced_head b l h.2.2) n X h.2.1,
      spaced_map n X (b :: l) h.2.2⟩

theorem spaced_advance (n : Nat) (l : List PlacedGlider) (h : Spaced l) : Spaced (l.map (advanceN n)) := by
  have e : moved n 0 = advanceN n := funext (moved_zero n)
  rw [← e]
  exact spaced_map n 0 l h

theorem spaced_prefix : ∀ (A : List PlacedGlider) (x : PlacedGlider), Spaced (A ++ [x]) →
    Spaced A ∧ x.kind = .C2 ∧ ∀ c, A.getLast? = some c → c.kind = .C2 ∧ C2Apart c x
  | [], x, h => ⟨trivial, h, fun _ e => by cases e⟩
  | [a], x, h => by
    refine ⟨h.1, h.2.2, fun c e => ?_⟩
    have : a = c := Option.some.inj e
    subst this
    exact ⟨h.1, h.2.1⟩
  | a :: b :: A, x, h => by
    obtain ⟨s, k, l⟩ := spaced_prefix (b :: A) x h.2.2
    refine ⟨⟨h.1, h.2.1, s⟩, k, fun c e => ?_⟩
    rw [List.getLast?_cons_cons] at e
    exact l c e

theorem behind_advance (n : Nat) (e b : PlacedGlider) (h : Behind e b) : Behind (advanceN n e) (advanceN n b) := by
  intro t
  rw [← advanceN_plus, ← advanceN_plus]
  exact h _

theorem slide_lo (X : Int) (p : PlacedGlider) : (Meeting.slide X p).lo = p.lo + X := moveBy_lo X p

theorem slide_hi (X : Int) (p : PlacedGlider) : (Meeting.slide X p).hi = p.hi + X := moveBy_hi X p

theorem behind_slide (X : Int) (e b : PlacedGlider) (h : Behind e b) :
    Behind (Meeting.slide X e) (Meeting.slide X b) := by
  intro t
  rw [advanceN_slide, advanceN_slide, slide_lo, slide_hi]
  have := h t
  omega

theorem gap_slide (X : Int) (p q : PlacedGlider) (k : Nat) :
    Free.gap (Meeting.slide X p) (Meeting.slide X q) k = Free.gap p q k := by
  unfold Free.gap
  rw [advanceN_slide, advanceN_slide, slide_lo, slide_hi]
  omega

theorem behind_widening (e : PlacedGlider) (he : e.kind = .Ebar) (right : List PlacedGlider) (s : Spaced right)
    (far : ∀ b, right.head? = some b → Behind e b) : Free.Widening 4 (e :: right) := by
  cases right with
  | nil => trivial
  | cons b l =>
    have kb := spaced_head b l s
    refine ⟨⟨?_, fun r _ => ?_⟩, spaced_widening _ s⟩
    · unfold Free.widening
      rw [he, kb]
      decide +kernel
    · have := far b rfl r
      unfold Free.gap
      omega

theorem apart_glue (x e : PlacedGlider) (right : List PlacedGlider) (h : x.hi ≤ e.lo)
    (k : Free.Apart 0 (e :: right)) :
    ∀ A : List PlacedGlider, Free.Apart 0 (A ++ [x]) → Free.Apart 0 (A ++ x :: e :: right)
  | [], _ => ⟨by omega, k⟩
  | [_], o => ⟨o.1, by omega, k⟩
  | _ :: b :: A, o => ⟨o.1, apart_glue x e right h k (b :: A) o.2⟩

theorem apart_glue4 (x e : PlacedGlider) (right : List PlacedGlider) (h : x.hi + 4 ≤ e.lo)
    (k : Free.Apart 4 (e :: right)) :
    ∀ A : List PlacedGlider, Free.Apart 4 (A ++ [x]) → Free.Apart 4 (A ++ x :: e :: right)
  | [], _ => ⟨h, k⟩
  | [_], o => ⟨o.1, h, k⟩
  | _ :: b :: A, o => ⟨o.1, apart_glue4 x e right h k (b :: A) o.2⟩

theorem joined_suffix (s : List PlacedGlider) : ∀ l : List PlacedGlider, Free.Joined (l ++ s) → Free.Joined s
  | [], h => h
  | a :: l, h => by
    refine joined_suffix s l ?_
    rw [List.cons_append] at h
    generalize l ++ s = r at h ⊢
    cases r with
    | nil => trivial
    | cons b r => exact h.2

theorem spaced_kinds : ∀ l : List PlacedGlider, Spaced l → ∀ g, g ∈ l → g.kind = .C2
  | [], _, _, hg => by cases hg
  | a :: l, h, g, hg => by
    rcases List.mem_cons.mp hg with e | m
    · rw [e]
      exact spaced_head a l h
    · cases l with
      | nil => cases m
      | cons b l => exact spaced_kinds (b :: l) h.2.2 g m

theorem spaced_far (t : Nat) : ∀ l : List PlacedGlider, Spaced l → Free.Apart 13 (l.map (advanceN t))
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    have ka : a.kind = .C2 := h.1
    have kb : b.kind = .C2 := spaced_head b l h.2.2
    have both := c2apart_moved a b ka kb t 0 h.2.1
    rw [moved_zero, moved_zero] at both
    obtain ⟨_, o, ho, h10, _⟩ := both
    exact ⟨c2_room _ _ ((advanceN_spec t a).1.trans ka) ((advanceN_spec t b).1.trans kb) o ho h10,
      spaced_far t (b :: l) h.2.2⟩

theorem flight_quiet (A right : List PlacedGlider) (e : PlacedGlider) (n : Nat) (ke : e.kind = .Ebar)
    (kA : Spaced A) (kr : Spaced right) (j : Free.Joined (A ++ e :: right))
    (o : ∀ k, k ≤ n → Free.Apart 4 ((A ++ e :: right).map (advanceN k))) :
    ∀ k, k ≤ n → ∀ i, spatial (rowOf ((A ++ e :: right).map (advanceN k))) i spatialF.length ≠ spatialF := by
  intro k hk
  have jk := joined_advance k _ j
  have ok := o k hk
  have kinds : ∀ l : List PlacedGlider, Spaced l → ∀ g, g ∈ l.map (advanceN k) → g.kind = .C2 := by
    intro l s g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    exact (advanceN_spec k p).1.trans (spaced_kinds l s p hp)
  rw [List.map_append, List.map_cons] at jk ok ⊢
  exact Quiet.ebar_quiet _ ((advanceN_spec k e).1.trans ke) _ (kinds right kr) (spaced_far k _ kr) _ (kinds A kA)
    (spaced_far k _ kA) jk ok

theorem crossing_quiet {c e0 : PlacedGlider} {T : Nat} {eL eR : Nat → Int} {a : Nat} {Y : Int} {b : Nat} {Z : Int}
    {d : Int} {m0 : Nat} (tile : C2Tile c e0 T eL eR a Y b Z d m0) (m : Nat) (hm : m ≤ m0) (X : Int)
    (A B : List PlacedGlider) (x e : PlacedGlider) (ex : x = Meeting.slide X (advanceN m c))
    (ey : e = Meeting.slide X (advanceN m e0)) (sA : Spaced A) (sB : Spaced B)
    (j : Free.Joined (A ++ [x, e] ++ B)) (o : Free.Apart 0 (A ++ [x, e] ++ B))
    (hA : ∀ t, t ≤ T - m → ∀ z, A.getLast? = some z → (advanceN t z).hi + 2 ≤ eL (m + t) + X)
    (hB : ∀ t, t ≤ T - m → ∀ z, B.head? = some z → eR (m + t) + X + 2 ≤ (advanceN t z).lo)
    (kA : ∀ z, A.getLast? = some z → ∃ g, g.kind = .C2 ∧ C2Apart g c ∧ advanceN m (Meeting.slide X g) = z)
    (kB : ∀ z, B.head? = some z → ∃ g, g.kind = .C2 ∧ C2Apart (moved a Y c) g ∧ advanceN m (Meeting.slide X g) = z ∧
      (advanceN m e0).hi + 8 ≤ (advanceN m g).lo) :
    ∀ t, t ≤ T - m → ∀ i,
      spatial (evolve t (rowOf (A ++ [x, e] ++ B))) i spatialF.length ≠ spatialF := by
  have mT : m ≤ T := Nat.le_trans hm tile.short
  have jxe : Free.Joined [x, e] := Quiet.joined_right _ _ (Quiet.joined_left _ B j)
  have oxe : Free.Apart 0 [x, e] := Quiet.apart_right _ _ _ (Quiet.apart_left _ _ B o)
  have rep : FliesFor m [c, e0] := fun k hk => tile.flies k (by omega)
  obtain ⟨eL', eR', M, E⟩ := transport0 tile.meet [x, e] m X jxe oxe rep mT (by rw [ex, ey]; rfl)
  have shifted : ∀ (l : List PlacedGlider), l ≠ [] → ∀ t,
      Quiet.Quiet (evolve t (rowOf (l.map (advanceN m)))) →
      Quiet.Quiet (evolve t (rowOf ((l.map (advanceN m)).map (Meeting.slide X)))) := by
    intro l ne t q
    rw [rowOf_slide X (by simpa using ne), evolve_shift]
    exact Quiet.quiet_shift _ _ q
  refine Quiet.sides_quiet M.span A B (spaced_kinds A sA) (spaced_kinds B sB) j o (spaced_flies A sA)
    (spaced_flies B sB) (fun t _ => spaced_far t A sA) (fun t _ => spaced_far t B sB)
    (fun t ht z hz => by rw [(E t ht).1]; exact hA t ht z hz)
    (fun t ht z hz => by rw [(E t ht).2]; exact hB t ht z hz)
    (fun t ht => by
      rw [(E t ht).1, (E t ht).2]
      have := tile.wide (m + t) (by omega)
      omega)
    (fun z hz t ht => ?_) (fun z hz t ht => ?_)
  · obtain ⟨g, kg, ap, eg⟩ := kA z hz
    have shape : [z] ++ [x, e] = ([g, c, e0].map (advanceN m)).map (Meeting.slide X) := by
      rw [← eg, advanceN_slide, ex, ey]
      rfl
    rw [shape]
    exact shifted _ (List.cons_ne_nil _ _) t (tile.quietLeft g kg ap m hm t ht)
  · obtain ⟨g, kg, ap, eg, far⟩ := kB z hz
    have shape : [x, e] ++ [z] = ([c, e0, g].map (advanceN m)).map (Meeting.slide X) := by
      rw [← eg, advanceN_slide, ex, ey]
      rfl
    rw [shape]
    exact shifted _ (List.cons_ne_nil _ _) t (tile.quietRight g kg ap m hm far t ht)

theorem enter (c e0 x e : PlacedGlider) (d : Int) (m0 : Nat) (kx : c.kind = x.kind) (ke : e0.kind = e.kind)
    (hx : HasReading x.kind) (he : HasReading e.kind) (closing : Free.widening c e0 ≤ 0)
    (jx : (x.rightPhase - e.leftPhase) % 14 = 0) (jc : (c.rightPhase - e0.leftPhase) % 14 = 0)
    (w w' : Int × Int) (r : Reads x e w) (r' : Reads c e0 w')
    (same : SamePair (kindPeriod x.kind) (kindPeriod e.kind) w w')
    (clear : ∀ k, k ≤ Free.period c e0 → 4 ≤ Free.gap c e0 k)
    (late : ∀ m, m0 < m → Free.gap c e0 m < d) (near : x.hi + d ≤ e.lo) (order : x.hi ≤ e.lo) :
    ∃ n m : Nat, ∃ X : Int, (n = 0 ∨ m = 0) ∧ m ≤ m0 ∧
      advanceN n x = Meeting.slide X (advanceN m c) ∧ advanceN n e = Meeting.slide X (advanceN m e0) ∧
      FliesFor n [x, e] ∧ (∀ k, k ≤ n → (advanceN k x).hi ≤ (advanceN k e).lo) ∧
      (n ≠ 0 → ∀ k, k ≤ n → (advanceN k x).hi + 4 ≤ (advanceN k e).lo) := by
  have z0 : ∀ p : PlacedGlider, advanceN 0 p = p := fun _ => rfl
  obtain ⟨n, m, X, h0, ex, ey⟩ := Meeting.head_times x e c e0 kx ke hx he jx jc w w' r r' same
  by_cases nz : n = 0
  · subst nz
    have back : ∀ (p q : PlacedGlider), p = Meeting.slide X q → q = Meeting.slide (-X) p := by
      intro p q hp
      subst hp
      refine Meeting.glider_ext _ _ rfl rfl ?_
      show q.d = q.d + X + -X
      omega
    have gx := back _ _ ((z0 x).symm.trans ex)
    have gy := back _ _ ((z0 e).symm.trans ey)
    have short : m ≤ m0 := by
      apply Classical.byContradiction
      intro long
      have small := late m (by omega)
      have g := Meeting.gap_of_slid c e0 x e m 0 (-X) gx gy
      rw [Nat.add_zero] at g
      rw [g] at small
      unfold Free.gap at small
      rw [z0, z0] at small
      omega
    refine ⟨0, m, X, Or.inl rfl, short, ex, ey, fun k hk => ?_, fun k hk => ?_, fun q => absurd rfl q⟩
    · have k0 : k = 0 := by omega
      subst k0
      have id0 : [x, e].map (advanceN 0) = [x, e] := rfl
      rw [id0]
      rfl
    · have k0 : k = 0 := by omega
      subst k0
      exact order
  · have mz : m = 0 := by omega
    subst mz
    rw [z0] at ex ey
    have cl : Free.widening x e ≤ 0 := by
      unfold Free.widening at closing ⊢
      rwa [kx, ke] at closing
    have P : Free.period x e = Free.period c e0 := by
      unfold Free.period
      rw [kx, ke]
    have gaps : ∀ k, k ≤ n → 4 ≤ Free.gap x e k := by
      intro k hk
      refine Meeting.far_closing x e n cl (fun j hj => ?_) k hk
      rw [Meeting.gap_of_slid x e c e0 n j X ex ey]
      exact clear j (by omega)
    refine ⟨n, 0, X, Or.inr rfl, Nat.zero_le _, ex, ey, fun k hk => ?_, fun k hk => ?_, fun _ k hk => ?_⟩
    · refine Free.flight k x [e] ⟨jx, trivial⟩ (fun j hj => ⟨?_, trivial⟩)
      have := gaps j (by omega)
      unfold Free.gap at this
      show (advanceN j x).hi + 4 ≤ (advanceN j e).lo
      omega
    · have := gaps k hk
      unfold Free.gap at this
      omega
    · have := gaps k hk
      unfold Free.gap at this
      omega

def lowC2 : Int :=
  (List.range 7).foldl (fun m t => min m (Check.glider (GliderKind.C2, t, 0)).entry.1) 0

theorem c2_low_entry : ∀ t : Fin 7, lowC2 ≤ (Check.glider (GliderKind.C2, t.val, 0)).entry.1 := by
  decide +kernel

theorem c2_low (g : PlacedGlider) (h : g.kind = .C2) (n : Nat) : g.d + lowC2 ≤ (advanceN n g).lo := by
  have k : (advanceN n g).kind = .C2 := (advanceN_spec n g).1.trans h
  have d : (advanceN n g).d = g.d := c2_d g h n
  have key : ∀ p : PlacedGlider, p.kind = .C2 → p.d + lowC2 ≤ p.lo := by
    intro p hp
    obtain ⟨kk, t, ht, pd⟩ := p
    simp only at hp
    subst hp
    have T : GliderKind.C2.returns.T = 7 := by decide +kernel
    have x := c2_low_entry ⟨t, by omega⟩
    have e : (Check.glider (GliderKind.C2, t, 0)).entry = (PlacedGlider.mk .C2 t ht pd).entry := by
      unfold PlacedGlider.entry Check.glider
      simp only [Nat.mod_eq_of_lt ht]
    rw [e] at x
    show pd + lowC2 ≤ pd + (PlacedGlider.mk .C2 t ht pd).entry.1
    try dsimp only at x
    omega
  have := key _ k
  omega

def ebarAt (t : Nat) : Int × Int :=
  let e := (Check.glider (GliderKind.Ebar, t, 0)).entry
  (e.1, e.1 + e.2.2)

theorem ebar_spread : ∀ t u : Fin 30, (ebarAt u.val).1 ≤ (ebarAt t.val).1 + 9 + (if u.val < t.val then 8 else 0) ∧
    (ebarAt u.val).2 ≤ (ebarAt t.val).2 + 8 + (if u.val < t.val then 8 else 0) := by
  decide +kernel

theorem ebar_drift (g : PlacedGlider) (h : g.kind = .Ebar) (n : Nat) :
    (advanceN n g).lo ≤ g.lo + 9 ∧ (advanceN n g).hi ≤ g.hi + 8 := by
  obtain ⟨a1, a2, a3⟩ := advanceN_spec n g
  have T : GliderKind.Ebar.returns.T = 30 := by decide +kernel
  have D : GliderKind.Ebar.returns.d = -8 := by decide +kernel
  have key : ∀ p : PlacedGlider, p.kind = .Ebar → p.lo = p.d + (ebarAt p.t).1 ∧ p.hi = p.d + (ebarAt p.t).2 := by
    intro p hp
    obtain ⟨kk, t, ht, pd⟩ := p
    simp only at hp
    subst hp
    have e : (Check.glider (GliderKind.Ebar, t, 0)).entry = (PlacedGlider.mk .Ebar t ht pd).entry := by
      unfold PlacedGlider.entry Check.glider
      simp only [Nat.mod_eq_of_lt ht]
    unfold ebarAt
    rw [e]
    refine ⟨rfl, ?_⟩
    show pd + (PlacedGlider.mk .Ebar t ht pd).entry.1 + ((PlacedGlider.mk .Ebar t ht pd).entry.2.2 : Int) = _
    dsimp only
    omega
  have k : (advanceN n g).kind = .Ebar := a1.trans h
  have gt : g.t < 30 := by
    have := g.ht
    rw [h, T] at this
    exact this
  rw [h, T] at a2
  rw [h, T, D] at a3
  have nt : (advanceN n g).t < 30 := by
    rw [a2]
    exact Nat.mod_lt _ (by omega)
  have sp := ebar_spread ⟨g.t, gt⟩ ⟨(advanceN n g).t, nt⟩
  dsimp only at sp
  have q : (advanceN n g).t < g.t → 1 ≤ (g.t + n) / 30 := by
    intro c
    rw [a2] at c
    omega
  obtain ⟨l1, h1⟩ := key _ k
  obtain ⟨l0, h0⟩ := key g h
  rw [l1, h1, l0, h0, a3]
  by_cases c : (advanceN n g).t < g.t
  · rw [ite_eq_left c] at sp
    have := q c
    omega
  · rw [ite_eq_right c] at sp
    omega

structure TileBox (c e0 : PlacedGlider) (T : Nat) (eL eR : Nat → Int) (a : Nat) (Y : Int) (b : Nat) (Z : Int)
    (m0 : Nat) : Prop where
  left : ∀ s, s ≤ T → min (c.d + lowC2 - 8) ((advanceN T (moved b Z e0)).lo - 7) ≤ eL s
  right : ∀ m, m ≤ m0 → ∀ s, m ≤ s → s ≤ T → eR s ≤ (advanceN m e0).hi + 8
  ebar : ∀ m, m ≤ m0 → (advanceN T (moved b Z e0)).hi + 8 ≤ (advanceN m e0).hi
  c2 : ∀ m, m ≤ m0 → (advanceN T (moved a Y c)).d + Check.reachC2 ≤ (advanceN m e0).hi

theorem pass_one {c e0 : PlacedGlider} {T : Nat} {eL eR : Nat → Int} {a : Nat} {Y : Int} {b : Nat} {Z : Int}
    {d : Int} {m0 : Nat} (tile : C2Tile c e0 T eL eR a Y b Z d m0) (A : List PlacedGlider) (x e : PlacedGlider)
    (right : List PlacedGlider) (h : Passing a Y d (A ++ [x]) e right) :
    ∃ S eL' eR', Span S eL' eR' (A ++ x :: e :: right)
        ((A ++ moved b Z e :: moved a Y x :: right).map (advanceN S)) ∧
      Passing a Y d (A.map (advanceN S)) (advanceN S (moved b Z e)) ((moved a Y x :: right).map (advanceN S)) ∧
      OverAt e (moved a Y x) true 0 ∧
      ∀ L R : Int, TileBox c e0 T eL eR a Y b Z m0 → (∀ g, g ∈ A ++ [x] → L + 8 ≤ g.d + lowC2) →
        L + 7 ≤ (advanceN S (moved b Z e)).lo → e.hi + 16 ≤ R → (∀ g, g ∈ right → g.d + Check.reachC2 ≤ R) →
        Box L R S eL' eR' ∧ (advanceN S (moved b Z e)).hi ≤ e.hi ∧
          (advanceN S (moved a Y x)).d + Check.reachC2 ≤ R := by
  obtain ⟨sA, kx, lastA⟩ := spaced_prefix A x h.leftSpaced
  have ke := h.ebar
  have whole : (A ++ [x]) ++ e :: right = A ++ x :: e :: right := by simp
  have J : Free.Joined (A ++ x :: e :: right) := whole ▸ h.joined
  have Jxe : Free.Joined (x :: e :: right) := joined_suffix _ A J
  obtain ⟨⟨o, ho, ho4⟩, xnear⟩ := h.near x (by simp)
  obtain ⟨o0, ho0, ho04⟩ := tile.over
  have kc : c.kind = x.kind := tile.ck.trans kx.symm
  have ke0 : e0.kind = e.kind := tile.ek.trans ke.symm
  have reads : ∀ (p q : PlacedGlider), p.kind = .C2 → ∀ v, overBetween p q = some v → Reads p q (0, v) := by
    intro p q kp v hv
    refine ⟨fun r => ?_, fun _ => hv⟩
    rw [kp] at r
    exact absurd r.1 (by simp [sideRows])
  have pc : kindPeriod .C2 = (-1, 0) := rfl
  have pe : (kindPeriod .Ebar).2 = -4 := by decide +kernel
  have same : SamePair (kindPeriod x.kind) (kindPeriod e.kind) (0, o) (0, o0) := by
    rw [kx, ke, pc]
    refine ⟨(o - o0) / 4 * (kindPeriod .Ebar).1, (o - o0) / 4, ?_, ?_⟩
    · show (0 : Int) - 0 = (o - o0) / 4 * (kindPeriod .Ebar).1 * (-1) + (o - o0) / 4 * (kindPeriod .Ebar).1
      rw [Int.mul_neg, Int.mul_one]
      omega
    · show o0 - o = (o - o0) / 4 * (kindPeriod .Ebar).1 * 0 + (o - o0) / 4 * (kindPeriod .Ebar).2
      rw [Int.mul_zero, pe]
      omega
  have hx : HasReading x.kind := by rw [kx]; exact Or.inr rfl
  have he : HasReading e.kind := by rw [ke]; exact Or.inl rfl
  have closing : Free.widening c e0 ≤ 0 := by
    unfold Free.widening
    rw [tile.ck, tile.ek]
    decide +kernel
  have xe : x.hi ≤ e.lo := by
    have app : ∀ A : List PlacedGlider, Free.Apart 0 (A ++ x :: e :: right) → x.hi + 0 ≤ e.lo := by
      intro A
      induction A with
      | nil => exact fun q => q.1
      | cons p A ih =>
        intro q
        cases A with
        | nil => exact q.2.1
        | cons p' A => exact ih q.2
    have := app A (whole ▸ h.apart)
    omega
  obtain ⟨n, m, X, h0, short, ex, ey, pairFlies, pairOrder, pairWide⟩ :=
    enter c e0 x e d m0 kc ke0 hx he closing Jxe.1 tile.meet.inJoined.1 (0, o) (0, o0) (reads x e kx o ho)
      (reads c e0 tile.ck o0 ho0) same tile.clear tile.late xnear xe
  have z0 : ∀ p : PlacedGlider, advanceN 0 p = p := fun _ => rfl
  have hm : m ≤ T := Nat.le_trans short tile.short
  have flown : FliesFor n (A ++ x :: e :: right) := by
    by_cases nz : n = 0
    · subst nz
      intro k hk
      have k0 : k = 0 := by omega
      subst k0
      have id0 : (A ++ x :: e :: right).map (advanceN 0) = A ++ x :: e :: right := List.map_id' _
      rw [id0]
      rfl
    · have mz : m = 0 := by omega
      subst mz
      rw [z0] at ex ey
      refine Meeting.flies_up_to A right x e c e0 n X J (spaced_flies _ h.leftSpaced)
        (widening_flies _ (joined_suffix _ [x] Jxe) (behind_widening e ke right h.rightSpaced h.far))
        (fun k _ => spaced_apart k _ h.leftSpaced) ?_ ex ey tile.clear
      unfold Free.widening
      rw [kx, ke]
      decide +kernel
  have kxn : (advanceN n x).kind = .C2 := (advanceN_spec n x).1.trans kx
  have ken : (advanceN n e).kind = .Ebar := (advanceN_spec n e).1.trans ke
  have An : Spaced (A.map (advanceN n)) := spaced_advance n A sA
  have Bn : Spaced (right.map (advanceN n)) := spaced_advance n right h.rightSpaced
  have shape : A.map (advanceN n) ++ [advanceN n x, advanceN n e] ++ right.map (advanceN n) =
      (A ++ x :: e :: right).map (advanceN n) := by simp
  have lastx : ((A ++ [x]).map (advanceN n)) = A.map (advanceN n) ++ [advanceN n x] := by simp
  have order : ∀ k, k ≤ n → Free.Apart 0 ((A ++ x :: e :: right).map (advanceN k)) := by
    intro k hk
    rw [List.map_append, List.map_cons, List.map_cons]
    have lastk : ((A ++ [x]).map (advanceN k)) = A.map (advanceN k) ++ [advanceN k x] := by simp
    refine apart_glue _ _ _ (pairOrder k hk) ?_ _ (by rw [← lastk]; exact spaced_apart k _ h.leftSpaced)
    exact apart_zero _ (Free.apart_widening 4 k _ (behind_widening e ke right h.rightSpaced h.far))
  have rep : FliesFor m [c, e0] := fun k hk => tile.flies k (by omega)
  have Jn : Free.Joined [advanceN n x, advanceN n e] := joined_advance n [x, e] ⟨Jxe.1, trivial⟩
  obtain ⟨eL', eR', M, E⟩ := transport0 tile.meet [advanceN n x, advanceN n e] m X Jn
    ⟨by have := pairOrder n (Nat.le_refl _); omega, trivial⟩ rep hm (by rw [ex, ey]; rfl)
  have outs : [advanceN T (moved b Z e0), advanceN T (moved a Y c)].map (Meeting.slide X) =
      [advanceN (T - m) (moved b Z (advanceN n e)), advanceN (T - m) (moved a Y (advanceN n x))] := by
    rw [ex, ey, moved_after b Z X m T hm, moved_after a Y X m T hm]
    rfl
  rw [outs] at M
  have period : ∀ (X' : Int) (p : PlacedGlider), p.kind = .C2 →
      advanceN m (Meeting.slide X' (moved (6 * m) (-X') p)) = p := by
    intro X' p kp
    unfold moved
    have back2 : Meeting.slide X' (Meeting.slide (-X') (advanceN (6 * m) p)) = advanceN (6 * m) p := by
      refine Meeting.glider_ext _ _ rfl rfl ?_
      show (advanceN (6 * m) p).d + -X' + X' = (advanceN (6 * m) p).d
      omega
    rw [back2, ← advanceN_plus, show m + 6 * m = 7 * m by omega, c2_period _ kp]
  have ec : moved (6 * m) (-X) (advanceN n x) = c := by
    unfold moved
    rw [ex, advanceN_slide, ← advanceN_plus, show 6 * m + m = 7 * m by omega, c2_period c tile.ck]
    refine Meeting.glider_ext _ _ rfl rfl ?_
    show c.d + X + -X = c.d
    omega
  have swap : ∀ (i : Nat) (X' : Int) (p : PlacedGlider), moved i X' (moved a Y p) = moved a Y (moved i X' p) := by
    intro i X' p
    show Meeting.slide X' (advanceN i (moved a Y p)) = moved a Y (Meeting.slide X' (advanceN i p))
    rw [moved_advanceN, moved_slide]
  have back : ∀ c2, A.getLast? = some c2 → ∃ g, g.kind = .C2 ∧ C2Apart g c ∧
      advanceN m (Meeting.slide X g) = advanceN n c2 := by
    intro c2 hc2
    obtain ⟨k2, ap⟩ := lastA c2 hc2
    have k2n : (advanceN n c2).kind = .C2 := (advanceN_spec n c2).1.trans k2
    have apn : C2Apart (advanceN n c2) (advanceN n x) := by
      have := c2apart_moved c2 x k2 kx n 0 ap
      rwa [moved_zero, moved_zero] at this
    refine ⟨moved (6 * m) (-X) (advanceN n c2), (kind_moved _ _ _).trans k2n, ?_, period X _ k2n⟩
    have := c2apart_moved _ _ k2n kxn (6 * m) (-X) apn
    rwa [ec] at this
  have nearLeft : ∀ t, t ≤ T - m → ∀ z, (A.map (advanceN n)).getLast? = some z → (advanceN t z).hi + 2 ≤ eL' t := by
    intro t ht c2n hc2n
    rw [List.getLast?_map, Option.map_eq_some_iff] at hc2n
    obtain ⟨c2, hc2, rfl⟩ := hc2n
    obtain ⟨g, kg, apg, eg⟩ := back c2 hc2
    have l := tile.left g kg apg (m + t) (by omega)
    rw [← eg, ← advanceN_plus, advanceN_slide, slide_hi, (E t ht).1, Nat.add_comm t m]
    omega
  have backB : ∀ z, (right.map (advanceN n)).head? = some z → ∃ g, g.kind = .C2 ∧ C2Apart (moved a Y c) g ∧
      advanceN m (Meeting.slide X g) = z ∧ (advanceN m e0).hi + 8 ≤ (advanceN m g).lo := by
    intro bn hbn
    rw [List.head?_map, Option.map_eq_some_iff] at hbn
    obtain ⟨b0, hb0, rfl⟩ := hbn
    have kb : b0.kind = .C2 := by
      cases right with
      | nil => cases hb0
      | cons b1 l =>
        have : b1 = b0 := Option.some.inj hb0
        subst this
        exact spaced_head b1 l h.rightSpaced
    have kbn : (advanceN n b0).kind = .C2 := (advanceN_spec n b0).1.trans kb
    have kmx : (moved a Y x).kind = .C2 := (kind_moved _ _ _).trans kx
    have j0 := c2apart_moved _ _ kmx kb n 0 (h.junction x b0 (by simp) hb0)
    rw [moved_zero, moved_zero, moved_advanceN] at j0
    have kmxn : (moved a Y (advanceN n x)).kind = .C2 := (kind_moved _ _ _).trans kxn
    have j1 := c2apart_moved _ _ kmxn kbn (6 * m) (-X) j0
    rw [swap, ec] at j1
    have eg := period X _ kbn
    have kg : (moved (6 * m) (-X) (advanceN n b0)).kind = .C2 := (kind_moved _ _ _).trans kbn
    generalize moved (6 * m) (-X) (advanceN n b0) = g at j1 eg kg
    have behind := behind_advance n _ _ (h.far b0 hb0) 0
    have z1 : ∀ p : PlacedGlider, advanceN 0 p = p := fun _ => rfl
    rw [z1, z1, ey, ← eg, advanceN_slide, slide_hi, slide_lo] at behind
    exact ⟨g, kg, j1, eg, by omega⟩
  have nearRight : ∀ t, t ≤ T - m → ∀ z, (right.map (advanceN n)).head? = some z → eR' t + 2 ≤ (advanceN t z).lo := by
    intro t ht bn hbn
    obtain ⟨g, kg, j1, eg, far⟩ := backB bn hbn
    have rr := tile.right g kg j1 m short far (m + t) (by omega) (by omega)
    rw [← eg, ← advanceN_plus, advanceN_slide, slide_lo, (E t ht).2, Nat.add_comm t m]
    omega
  have crossingQuiet : ∀ t, t ≤ T - m → ∀ i, spatial (evolve t (rowOf (A.map (advanceN n) ++
      [advanceN n x, advanceN n e] ++ right.map (advanceN n)))) i spatialF.length ≠ spatialF :=
    crossing_quiet tile m short X _ _ _ _ ex ey An Bn (by rw [shape]; exact joined_advance n _ J)
      (by rw [shape]; exact order n (Nat.le_refl _))
      (fun t ht z hz => by rw [← (E t ht).1]; exact nearLeft t ht z hz)
      (fun t ht z hz => by rw [← (E t ht).2]; exact nearRight t ht z hz)
      (fun z hz => by
        rw [List.getLast?_map, Option.map_eq_some_iff] at hz
        obtain ⟨c2, hc2, rfl⟩ := hz
        exact back c2 hc2)
      backB
  have quietRow : ∀ k, k ≤ n → ∀ i,
      spatial (rowOf ((A ++ x :: e :: right).map (advanceN k))) i spatialF.length ≠ spatialF := by
    by_cases nz : n = 0
    · intro k hk i
      have kn : k = n := by omega
      rw [kn, ← shape]
      exact crossingQuiet 0 (Nat.zero_le _) i
    · have split : ∀ k : Nat, (A ++ x :: e :: right).map (advanceN k) =
          (A ++ [x] ++ e :: right).map (advanceN k) := fun k => by simp
      intro k hk
      rw [split k]
      refine flight_quiet (A ++ [x]) right e n ke h.leftSpaced h.rightSpaced h.joined (fun j hj => ?_) k hk
      rw [← split j, List.map_append, List.map_cons, List.map_cons]
      have lastj : ((A ++ [x]).map (advanceN j)) = A.map (advanceN j) ++ [advanceN j x] := by simp
      refine apart_glue4 _ _ _ (pairWide nz j hj) ?_ _ (by
        rw [← lastj]; exact Free.apart_widening 4 j _ (spaced_widening _ h.leftSpaced))
      exact Free.apart_widening 4 j _ (behind_widening e ke right h.rightSpaced h.far)
  obtain ⟨eLf, eRf, pre, preBox⟩ := flight_span_box (A ++ x :: e :: right) (by simp) J n flown order quietRow
  obtain ⟨eLm, eRm, F, FBox⟩ := frame_span_box M.span (A.map (advanceN n)) (right.map (advanceN n))
    (by rw [shape]; exact joined_advance n _ J) (by rw [shape]; exact order n (Nat.le_refl _))
    (spaced_flies _ An) (spaced_flies _ Bn) (spaced_joined _ Bn)
    (fun t _ => spaced_apart t _ An) (fun t _ => spaced_apart t _ Bn) nearLeft nearRight crossingQuiet
  have S : ∀ p : PlacedGlider, advanceN (T - m + n) p = advanceN (T - m) (advanceN n p) :=
    fun p => advanceN_plus _ _ p
  have Sm : ∀ (a : Nat) (Y : Int) (p : PlacedGlider),
      advanceN (T - m + n) (moved a Y p) = advanceN (T - m) (moved a Y (advanceN n p)) := by
    intro a Y p
    rw [S, moved_advanceN a Y n]
  have mm : ∀ l : List PlacedGlider, l.map (advanceN (T - m + n)) = (l.map (advanceN n)).map (advanceN (T - m)) :=
    fun l => map_advanceN_plus _ _ l
  have result : (A.map (advanceN n)).map (advanceN (T - m)) ++
        [advanceN (T - m) (moved b Z (advanceN n e)), advanceN (T - m) (moved a Y (advanceN n x))] ++
        (right.map (advanceN n)).map (advanceN (T - m)) =
      A.map (advanceN (T - m + n)) ++ advanceN (T - m + n) (moved b Z e) ::
        (moved a Y x :: right).map (advanceN (T - m + n)) := by
    rw [List.map_cons, ← mm, ← mm, Sm, Sm]
    simp
  rw [result, shape] at F
  obtain ⟨eL'', eR'', whole', seqBox⟩ := Span.seq pre F
  have boxed : ∀ L R : Int, TileBox c e0 T eL eR a Y b Z m0 → (∀ g, g ∈ A ++ [x] → L + 8 ≤ g.d + lowC2) →
      L + 7 ≤ (advanceN (T - m + n) (moved b Z e)).lo → e.hi + 16 ≤ R →
      (∀ g, g ∈ right → g.d + Check.reachC2 ≤ R) →
      Box L R (T - m + n) eL'' eR'' ∧ (advanceN (T - m + n) (moved b Z e)).hi ≤ e.hi ∧
        (advanceN (T - m + n) (moved a Y x)).d + Check.reachC2 ≤ R := by
    intro L R tb hl hfin hR hr
    have DE : advanceN (T - m + n) (moved b Z e) = Meeting.slide X (advanceN T (moved b Z e0)) := by
      rw [Sm, ey, moved_after b Z X m T hm]
    have DC : advanceN (T - m + n) (moved a Y x) = Meeting.slide X (advanceN T (moved a Y c)) := by
      rw [Sm, ex, moved_after a Y X m T hm]
    have eh : (advanceN n e).hi = (advanceN m e0).hi + X := by
      rw [ey, slide_hi]
    have drift := (ebar_drift e ke n).2
    have d3 : x.d = c.d + X := by
      have := congrArg PlacedGlider.d ex
      rw [c2_d x kx] at this
      change x.d = (advanceN m c).d + X at this
      rwa [c2_d c tile.ck] at this
    have lastRight : ∀ (l : List PlacedGlider), Spaced l → (∀ g, g ∈ l → g.d + Check.reachC2 ≤ R) →
        ∀ t z, l.getLast? = some z → (advanceN t z).hi ≤ R := by
      intro l sl hl t z hz
      have mem := List.mem_of_getLast? hz
      have := Check.c2_hi z (spaced_kinds l sl z mem) t
      have := hl z mem
      omega
    have leftHead : ∀ (l : List PlacedGlider), (∀ g, g ∈ l → g.kind = .C2) → (∀ g, g ∈ l → L + 8 ≤ g.d + lowC2) →
        ∀ t z, l.head? = some z → L ≤ (advanceN t z).lo := by
      intro l kl hl t z hz
      have mem := List.mem_of_head? hz
      have := c2_low z (kl z mem) t
      have := hl z mem
      omega
    refine ⟨seqBox L R (preBox L R (fun t _ z hz => ?_) (fun t _ z hz => ?_))
      (FBox L R (fun t ht => ?_) (fun t _ z hz => ?_) (fun t _ z hz => ?_)), ?_, ?_⟩
    · have hz' : (A ++ [x]).head? = some z := by
        cases A with
        | nil => exact hz
        | cons p A => exact hz
      exact leftHead _ (spaced_kinds _ h.leftSpaced) hl t z hz'
    · cases right with
      | nil =>
        have e1 : (A ++ [x, e]).getLast? = some e := by simp
        rw [e1] at hz
        have := Option.some.inj hz
        subst this
        have := (ebar_drift e ke t).2
        omega
      | cons b0 l =>
        have e1 : (A ++ x :: e :: b0 :: l).getLast? = (b0 :: l).getLast? := by
          rw [show A ++ x :: e :: b0 :: l = (A ++ [x, e]) ++ (b0 :: l) by simp, List.getLast?_append]
          obtain ⟨w, hw⟩ : ∃ w, (b0 :: l).getLast? = some w :=
            ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
          rw [hw]
          rfl
        rw [e1] at hz
        exact lastRight _ h.rightSpaced hr t z hz
    · have l := tb.left (m + t) (by omega)
      have q := hfin
      rw [DE, slide_lo] at q
      have := hl x (by simp)
      have r := tb.right m short (m + t) (by omega) (by omega)
      rw [(E t ht).1, (E t ht).2]
      omega
    · rw [List.head?_map, Option.map_eq_some_iff] at hz
      obtain ⟨g, hg, rfl⟩ := hz
      have mem := List.mem_of_head? hg
      have := c2_low g (spaced_kinds _ sA g mem) (t + n)
      rw [← advanceN_plus]
      have := hl g (List.mem_append_left _ mem)
      omega
    · rw [List.getLast?_map, Option.map_eq_some_iff] at hz
      obtain ⟨g, hg, rfl⟩ := hz
      rw [← advanceN_plus]
      exact lastRight _ h.rightSpaced hr _ g hg
    · have := tb.ebar m short
      rw [DE, slide_hi]
      omega
    · have := tb.c2 m short
      rw [DC]
      show (advanceN T (moved a Y c)).d + X + Check.reachC2 ≤ R
      omega
  have jn := whole'.outJoined
  have ap := whole'.outOrder
  have outShape : (A ++ moved b Z e :: moved a Y x :: right).map (advanceN (T - m + n)) =
      A.map (advanceN (T - m + n)) ++ advanceN (T - m + n) (moved b Z e) ::
        (moved a Y x :: right).map (advanceN (T - m + n)) := by simp
  rw [← outShape] at whole'
  refine ⟨T - m + n, eL'', eR'', whole', ?_, ?_, boxed⟩
  · have kmx : (moved a Y x).kind = .C2 := (kind_moved _ _ _).trans kx
    have DE : advanceN (T - m + n) (moved b Z e) = Meeting.slide X (advanceN T (moved b Z e0)) := by
      rw [Sm, ey, moved_after b Z X m T hm]
    have DC : advanceN (T - m + n) (moved a Y x) = Meeting.slide X (advanceN T (moved a Y c)) := by
      rw [Sm, ex, moved_after a Y X m T hm]
    have sR : Spaced (moved a Y x :: right) := by
      cases right with
      | nil => exact kmx
      | cons b0 l => exact ⟨kmx, h.junction x b0 (by simp) rfl, h.rightSpaced⟩
    have lastS : ∀ cS, (A.map (advanceN (T - m + n))).getLast? = some cS →
        ∃ c2, A.getLast? = some c2 ∧ cS = advanceN (T - m + n) c2 := by
      intro cS hcS
      rw [List.getLast?_map, Option.map_eq_some_iff] at hcS
      obtain ⟨c2, h1, h2⟩ := hcS
      exact ⟨c2, h1, h2.symm⟩
    refine ⟨spaced_advance _ _ sA, spaced_advance _ _ sR, ?_, outShape ▸ jn, outShape ▸ ap, ?_, ?_, ?_⟩
    · exact (advanceN_spec _ _).1.trans ((kind_moved _ _ _).trans ke)
    · intro cS hcS
      obtain ⟨c2, hc2, rfl⟩ := lastS cS hcS
      obtain ⟨k2, ap2⟩ := lastA c2 hc2
      obtain ⟨g, kg, apg, eg⟩ := back c2 hc2
      have gS : advanceN (T - m + n) c2 = Meeting.slide X (advanceN T g) := by
        rw [S, ← eg, ← advanceN_plus, show T - m + m = T by omega, advanceN_slide]
      refine ⟨?_, ?_⟩
      · have k2S : (advanceN (T - m + n) c2).kind = .C2 := (advanceN_spec _ _).1.trans k2
        have keS : (advanceN (T - m + n) (moved b Z e)).kind = .Ebar :=
          (advanceN_spec _ _).1.trans ((kind_moved _ _ _).trans ke)
        rw [over_iff _ _ _ _ (cols_C2 _ k2S) (cols_Ebar _ keS)]
        obtain ⟨_, o2, ho2, _, h24⟩ := ap2
        rw [over_cols _ _ _ _ (cols_C2 _ k2) (cols_C2 _ kx)] at ho2
        have ke' : (moved b Z e0).kind = .Ebar := (kind_moved _ _ _).trans tile.ek
        have out := (overAt_iff _ _ _ _ (cols_Ebar _ ke') (cols_C2 _ tile.ck) false 3).mp tile.outE
        obtain ⟨q, hq⟩ := ebar_d _ ke' T
        have d1 : (advanceN (T - m + n) c2).d = c2.d := c2_d _ k2 _
        have d2 : (advanceN (T - m + n) (moved b Z e)).d = (moved b Z e0).d - 8 * q + X := by
          rw [DE]
          show (advanceN T (moved b Z e0)).d + X = _
          rw [hq]
        have d3 : x.d = c.d + X := by
          have := congrArg PlacedGlider.d ex
          rw [c2_d x kx] at this
          change x.d = (advanceN m c).d + X at this
          rwa [c2_d c tile.ck] at this
        dsimp only at ho2 out ⊢
        rw [d1, d2]
        split at ho2
        · have := Option.some.inj ho2
          unfold overOf at this out ⊢
          try simp only [Bool.false_eq_true, ite_false] at out ⊢
          omega
        · cases ho2
      · rw [gS, DE, slide_hi, slide_lo]
        have := tile.room g kg apg
        omega
    · intro b1 hb1
      have : advanceN (T - m + n) (moved a Y x) = b1 := Option.some.inj hb1
      subst this
      rw [DE, DC]
      exact behind_slide X _ _ tile.behind
    · intro cS b1 hcS hb1
      have : advanceN (T - m + n) (moved a Y x) = b1 := Option.some.inj hb1
      subst this
      obtain ⟨c2, hc2, rfl⟩ := lastS cS hcS
      obtain ⟨k2, ap2⟩ := lastA c2 hc2
      have k2m : (moved a Y c2).kind = .C2 := (kind_moved _ _ _).trans k2
      have both := c2apart_moved _ _ k2m kmx (T - m + n) 0 (c2apart_moved c2 x k2 kx a Y ap2)
      rw [moved_zero, moved_zero] at both
      rwa [moved_advanceN a Y _ c2] at both
  · have new := (overAt_iff _ _ _ _ (cols_Ebar _ tile.ek) (cols_C2 _ ((kind_moved a Y c).trans tile.ck)) true 0).mp
      tile.newC
    have kmx : (moved a Y x).kind = .C2 := (kind_moved _ _ _).trans kx
    rw [overAt_iff _ _ _ _ (cols_Ebar _ ke) (cols_C2 _ kmx)]
    obtain ⟨q1, h1⟩ := ebar_d e ke n
    obtain ⟨q2, h2⟩ := ebar_d e0 tile.ek m
    have d1 : e.d - 8 * q1 = e0.d - 8 * q2 + X := by
      rw [← h1, ← h2]
      exact congrArg PlacedGlider.d ey
    have d2 : (moved a Y x).d = (moved a Y c).d + X := by
      have d3 : x.d = c.d + X := by
        have := congrArg PlacedGlider.d ex
        rw [c2_d x kx] at this
        change x.d = (advanceN m c).d + X at this
        rwa [c2_d c tile.ck] at this
      show (advanceN a x).d + Y = (advanceN a c).d + Y + X
      rw [c2_d x kx, c2_d c tile.ck]
      omega
    dsimp only at new ⊢
    try simp only [ite_true] at new ⊢
    rw [d2]
    unfold overOf at new ⊢
    omega

def Final : List PlacedGlider → Prop
  | [] => False
  | e :: cs => e.kind = .Ebar ∧ Spaced cs ∧ ∀ b, cs.head? = some b → Behind e b

theorem passing {c e0 : PlacedGlider} {T : Nat} {eL eR : Nat → Int} {a : Nat} {Y : Int} {b : Nat} {Z : Int}
    {d : Int} {m0 : Nat}
    (tile : C2Tile c e0 T eL eR a Y b Z d m0) : ∀ (n : Nat) (left : List PlacedGlider) (e : PlacedGlider)
    (right : List PlacedGlider), left.length = n → Passing a Y d left e right →
    ∃ S eL' eR', Span S eL' eR' (left ++ e :: right)
        ((crossed b Z n e :: (left.map (moved a Y) ++ right)).map (advanceN S)) ∧
      Final ((crossed b Z n e :: (left.map (moved a Y) ++ right)).map (advanceN S)) ∧
      (∀ x, left.getLast? = some x → OverAt e (moved a Y x) true 0) ∧
      ∀ L R : Int, TileBox c e0 T eL eR a Y b Z m0 → (∀ g, g ∈ left → L + 8 ≤ g.d + lowC2) →
        L + 16 ≤ (advanceN S (crossed b Z n e)).lo → e.hi + 16 ≤ R → (∀ g, g ∈ right → g.d + Check.reachC2 ≤ R) →
        Box L R S eL' eR' := by
  intro n
  induction n with
  | zero =>
    intro left e right len h
    have : left = [] := List.eq_nil_of_length_eq_zero len
    subst this
    have id0 : ∀ l : List PlacedGlider, l.map (advanceN 0) = l := fun l => List.map_id' l
    have flies : FliesFor 0 (e :: right) := by
      intro k hk
      have k0 : k = 0 := by omega
      subst k0
      rw [id0]
      rfl
    have o4 : Free.Apart 4 (e :: right) := by
      have := Free.apart_widening 4 0 _ (behind_widening e h.ebar right h.rightSpaced h.far)
      rwa [id0] at this
    obtain ⟨eL', eR', s, sBox⟩ := flight_span_box (e :: right) (List.cons_ne_nil _ _) h.joined 0 flies
      (fun k hk => by
        have k0 : k = 0 := by omega
        subst k0
        rw [id0]
        exact h.apart)
      (flight_quiet [] right e 0 h.ebar trivial h.rightSpaced h.joined (fun k hk => by
        have k0 : k = 0 := by omega
        subst k0
        rw [List.nil_append, id0]
        exact o4))
    refine ⟨0, eL', eR', s, ?_, fun x hx => (by cases hx), fun L R _ _ hfin hR hr => ?_⟩
    · rw [id0]
      exact ⟨h.ebar, h.rightSpaced, h.far⟩
    refine sBox L R (fun t ht z hz => ?_) (fun t ht z hz => ?_)
    · have := Option.some.inj hz
      subst this
      have t0 : t = 0 := by omega
      subst t0
      change L + 16 ≤ e.lo at hfin
      show L ≤ e.lo
      omega
    · have t0 : t = 0 := by omega
      subst t0
      have mem := List.mem_of_getLast? hz
      rcases List.mem_cons.mp mem with k | k
      · subst k
        show z.hi ≤ R
        omega
      · have := Check.c2_hi z (spaced_kinds right h.rightSpaced z k) 0
        have := hr z k
        omega
  | succ n ih =>
    intro left e right len h
    rcases List.eq_nil_or_concat left with nil | ⟨A, x, split⟩
    · subst nil
      cases len
    · rw [List.concat_eq_append] at split
      subst split
      have lenA : A.length = n := by simpa using len
      have whole : (A ++ [x]) ++ e :: right = A ++ x :: e :: right := by simp
      obtain ⟨S, eL1, eR1, first, next, newborn, box1⟩ := pass_one tile A x e right h
      obtain ⟨S', eL2, eR2, rest, final, _, box2⟩ := ih (A.map (advanceN S)) (advanceN S (moved b Z e))
        ((moved a Y x :: right).map (advanceN S)) (by simpa using lenA) next
      have shape : (A ++ moved b Z e :: moved a Y x :: right).map (advanceN S) =
          A.map (advanceN S) ++ advanceN S (moved b Z e) :: (moved a Y x :: right).map (advanceN S) := by simp
      have com : (A.map (advanceN S)).map (moved a Y) = (A.map (moved a Y)).map (advanceN S) := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro p _
        exact (moved_advanceN a Y S p).symm
      have result : (crossed b Z n (advanceN S (moved b Z e)) ::
            ((A.map (advanceN S)).map (moved a Y) ++ (moved a Y x :: right).map (advanceN S))).map (advanceN S') =
          (crossed b Z (n + 1) e :: ((A ++ [x]).map (moved a Y) ++ right)).map (advanceN (S' + S)) := by
        rw [map_advanceN_plus, com, ← crossed_advanceN]
        show _ = (List.map (advanceN S) (crossed b Z n (moved b Z e) :: _)).map (advanceN S')
        simp
      have finalE : advanceN S' (crossed b Z n (advanceN S (moved b Z e))) =
          advanceN (S' + S) (crossed b Z (n + 1) e) := (List.cons.inj result).1
      rw [result] at rest final
      rw [shape] at first
      obtain ⟨eL', eR', both, seqBox⟩ := Span.seq first rest
      rw [← whole] at both
      refine ⟨S' + S, eL', eR', both, final, fun x' hx' => ?_, fun L R tb hl hfin hR hr => ?_⟩
      · have : x = x' := by simpa using hx'
        subst this
        exact newborn
      have e1 : L + 7 ≤ (advanceN S (moved b Z e)).lo := by
        cases hA : A.getLast? with
        | none =>
          have An : A = [] := List.getLast?_eq_none_iff.mp hA
          have n0 : n = 0 := by rw [← lenA, An]; rfl
          rw [← finalE, n0] at hfin
          change L + 16 ≤ (advanceN S' (advanceN S (moved b Z e))).lo at hfin
          have k : (advanceN S (moved b Z e)).kind = .Ebar :=
            (advanceN_spec _ _).1.trans ((kind_moved _ _ _).trans h.ebar)
          have := (ebar_drift _ k S').1
          omega
        | some g =>
          have gm := List.mem_of_getLast? hA
          have := hl g (List.mem_append_left _ gm)
          have before : ∀ (l : List PlacedGlider) (y z : PlacedGlider) (r : List PlacedGlider),
              l.getLast? = some y → Free.Apart 0 (l ++ z :: r) → y.hi + 0 ≤ z.lo := by
            intro l y z r
            induction l with
            | nil => intro q; cases q
            | cons p l ih =>
              intro q ap
              cases l with
              | nil =>
                have := Option.some.inj q
                subst this
                exact ap.1
              | cons p' l =>
                rw [List.getLast?_cons_cons] at q
                exact ih q ap.2
          have near := before _ (advanceN S g) _ _ (by rw [List.getLast?_map, hA]; rfl) next.apart
          have := c2_low g (spaced_kinds _ (spaced_prefix A x h.leftSpaced).1 g gm) S
          have : (advanceN S g).lo ≤ (advanceN S g).hi := by unfold PlacedGlider.hi; omega
          omega
      obtain ⟨b1, eh, cd⟩ := box1 L R tb hl e1 hR hr
      refine seqBox L R b1 (box2 L R tb (fun g hg => ?_) (by rw [finalE]; exact hfin) (by omega) (fun g hg => ?_))
      · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
        have k := spaced_kinds _ (spaced_prefix A x h.leftSpaced).1 g0 hg0
        rw [c2_d g0 k]
        exact hl g0 (List.mem_append_left _ hg0)
      · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
        rcases List.mem_cons.mp hg0 with k | k
        · subst k
          exact cd
        · have k2 := spaced_kinds _ h.rightSpaced g0 k
          rw [c2_d g0 k2]
          exact hr g0 k

end Passes

open Passes in
theorem ebar_passes {c e0 : PlacedGlider} {T : Nat} {eL eR : Nat → Int} {a : Nat} {Y : Int} {b : Nat} {Z : Int}
    {d : Int} {m0 : Nat} (tile : C2Tile c e0 T eL eR a Y b Z d m0) (cs : List PlacedGlider) (e : PlacedGlider)
    (s : Spaced cs) (ke : e.kind = .Ebar) (j : Free.Joined (cs ++ [e])) (ap : Free.Apart 0 (cs ++ [e]))
    (near : ∀ x, cs.getLast? = some x → Over x e 3 ∧ x.hi + d ≤ e.lo) :
    ∃ S eL' eR', Meeting S eL' eR' (cs ++ [e]) ((crossed b Z cs.length e :: cs.map (moved a Y)).map (advanceN S)) ∧
      ∀ x, cs.getLast? = some x → OverAt e (moved a Y x) true 0 := by
  obtain ⟨S, eL', eR', span, final, newborn, _⟩ := passing tile cs.length cs e [] rfl
    ⟨s, trivial, ke, j, ap, near, (fun _ hb => by cases hb), (fun _ _ _ hb => by cases hb)⟩
  rw [List.append_nil] at span final
  have flying : ∀ out : List PlacedGlider, Final out → Free.Joined out →
      Free.Flies out ∧ ∀ n, Free.Apart 0 (out.map (advanceN n)) := by
    intro out f jo
    cases out with
    | nil => exact f.elim
    | cons x l =>
      have w := behind_widening x f.1 l f.2.1 f.2.2
      exact ⟨widening_flies _ jo w, fun n => apart_zero _ (Free.apart_widening 4 n _ w)⟩
  have o := flying _ final span.outJoined
  exact ⟨S, eL', eR', span.toMeeting o.1 o.2, newborn⟩

end Rule110
