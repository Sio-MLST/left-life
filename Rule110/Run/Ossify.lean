import Rule110.Run.Passes
import Rule110.Run.Crossings
import Rule110.Clusters.Carries

namespace Rule110

namespace A4s

open Free Check Passes

def kl (g : PlacedGlider) (o : Int × Int) : Int := Meeting.leftKey g o
def kr (g : PlacedGlider) (o : Int × Int) : Int := Meeting.rightKey g o

theorem up_of_keys (p q : PlacedGlider) (x y : Int × Int) (hp : sideRows p.kind = some x)
    (hq : sideRows q.kind = some y) (u : Int) (h : kl q y - kr p x = 14 * u) : upBetween 0 p q = some u := by
  unfold kl kr Meeting.leftKey Meeting.rightKey at h
  unfold upBetween PlacedGlider.upKey
  rw [hp, hq]
  show (if (3 * q.d - 2 * (0 - (q.t : Int)) + y.1 - (3 * p.d - 2 * (0 - (p.t : Int)) + x.2)) % 14 = 0 then
    some ((3 * q.d - 2 * (0 - (q.t : Int)) + y.1 - (3 * p.d - 2 * (0 - (p.t : Int)) + x.2)) / 14) else none) = some u
  rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem rows_A4_some : (sideRows .A4).isSome = true ∧
    ((sideRows .A4).map fun o => o.2 - o.1) = some 30 := by
  set_option maxRecDepth 100000 in decide +kernel

def rowsA : Int × Int := (sideRows .A4).get rows_A4_some.1

theorem rowsA_eq : sideRows .A4 = some rowsA := (Option.some_get rows_A4_some.1).symm

theorem rowsA_width : rowsA.2 - rowsA.1 = 30 := by
  have h := rows_A4_some.2
  rw [rowsA_eq] at h
  exact Option.some.inj h

def rowsE : Int × Int := (ebarRowLeft, ebarRowRight)

theorem rows4 (p : PlacedGlider) (h : p.kind = .A4) : sideRows p.kind = some rowsA := by rw [h]; exact rowsA_eq

theorem rowsEbar (p : PlacedGlider) (h : p.kind = .Ebar) : sideRows p.kind = some rowsE := by rw [h]; rfl

theorem a4T : GliderKind.A4.returns.T = 3 ∧ GliderKind.A4.returns.d = 2 := by decide +kernel
theorem ebarT : GliderKind.Ebar.returns.T = 30 ∧ GliderKind.Ebar.returns.d = -8 := by decide +kernel

theorem key4 (g : PlacedGlider) (h : g.kind = .A4) (n : Nat) (o : Int × Int) :
    kl (advanceN n g) o = kl g o + 2 * n ∧ kr (advanceN n g) o = kr g o + 2 * n := by
  have s := advanceN_spec n g
  have t3 := g.ht
  rw [h, a4T.1] at s t3
  rw [a4T.2] at s
  unfold kl kr Meeting.leftKey Meeting.rightKey
  rw [s.2.1, s.2.2]
  generalize g.t = t at t3 ⊢
  omega

theorem keyE (g : PlacedGlider) (h : g.kind = .Ebar) (n : Nat) (o : Int × Int) :
    ∃ q : Int, kl (advanceN n g) o = kl g o + 2 * n - 84 * q := by
  have s := advanceN_spec n g
  have t30 := g.ht
  rw [h, ebarT.1] at s t30
  rw [ebarT.2] at s
  refine ⟨(((g.t + n) / 30 : Nat) : Int), ?_⟩
  unfold kl Meeting.leftKey
  rw [s.2.1, s.2.2]
  generalize g.t = t at t30 ⊢
  omega

theorem key_slide (g : PlacedGlider) (X : Int) (o : Int × Int) :
    kl (Meeting.slide X g) o = kl g o + 3 * X ∧ kr (Meeting.slide X g) o = kr g o + 3 * X := by
  unfold kl kr Meeting.leftKey Meeting.rightKey
  show 3 * (g.d + X) - 2 * (0 - (g.t : Int)) + o.1 = _ ∧ 3 * (g.d + X) - 2 * (0 - (g.t : Int)) + o.2 = _
  omega

theorem up4 (p q : PlacedGlider) (hp : p.kind = .A4) (hq : q.kind = .A4) (u : Int)
    (h : upBetween 0 p q = some u) : kl q rowsA - kr p rowsA = 14 * u := by
  obtain ⟨x, y, hx, hy, k⟩ := Meeting.up_keys p q u h
  rw [rows4 p hp] at hx
  rw [rows4 q hq] at hy
  obtain rfl : rowsA = x := Option.some.inj hx
  obtain rfl : rowsA = y := Option.some.inj hy
  unfold kl kr
  omega

theorem up4E (p q : PlacedGlider) (hp : p.kind = .A4) (hq : q.kind = .Ebar) (u : Int)
    (h : upBetween 0 p q = some u) : kl q rowsE - kr p rowsA = 14 * u := by
  obtain ⟨x, y, hx, hy, k⟩ := Meeting.up_keys p q u h
  rw [rows4 p hp] at hx
  rw [rowsEbar q hq] at hy
  obtain rfl : rowsA = x := Option.some.inj hx
  obtain rfl : rowsE = y := Option.some.inj hy
  unfold kl kr
  omega

theorem size4 : ∀ s t : Fin GliderKind.A4.returns.T,
    (Quiet.base .A4 s).hi + 200 ≤ (Quiet.base .A4 t).lo + 300 := by decide +kernel

theorem room_of_up (p q : PlacedGlider) (hp : p.kind = .A4) (hq : q.kind = .A4) (u : Int)
    (h : upBetween 0 p q = some u) (big : 71 ≤ u) : p.hi + 200 ≤ q.lo := by
  have k := up4 p q hp hq u h
  have w := rowsA_width
  obtain ⟨s, ep⟩ := Quiet.eq_base p _ hp
  obtain ⟨t, eq⟩ := Quiet.eq_base q _ hq
  have z := size4 s t
  have a : p.hi = (Quiet.base .A4 s).hi + p.d := by
    have x : (Meeting.slide p.d (Quiet.base .A4 s)).hi = (Quiet.base .A4 s).hi + p.d := moveBy_hi _ _
    rwa [← ep] at x
  have b : q.lo = (Quiet.base .A4 t).lo + q.d := by
    have x : (Meeting.slide q.d (Quiet.base .A4 t)).lo = (Quiet.base .A4 t).lo + q.d := moveBy_lo _ _
    rwa [← eq] at x
  have pt := p.ht
  have qt := q.ht
  rw [hp, a4T.1] at pt
  rw [hq, a4T.1] at qt
  unfold kl kr Meeting.leftKey Meeting.rightKey at k
  omega

theorem design_room (q : Nat) (hq : q < 3) (e : Int) (k : Nat) (hk : 11 ≤ k) :
    (((blockA4 1 17).advanceN ((q + 1) % 3)).shift
        (e - (blockRight .B q - blockLeft .B q) - 28 * (k : Int) - blockRight .B ((q + 1) % 3))).toPlaced.hi + 200 ≤
      (((blockA4 1 17).advanceN q).shift (e - blockRight .B q)).toPlaced.lo := by
  have kind : ∀ (n : Nat) (X : Int), (((blockA4 1 17).advanceN n).shift X).toPlaced.kind = .A4 := by
    intro n X
    exact (Part.advanceN_spec n (blockA4 1 17)).1.trans rfl
  exact room_of_up _ _ (kind _ _) (kind _ _) _ (block_ossifier_up q hq e k) (by omega)

theorem apart_adv (p q : PlacedGlider) (hp : p.kind = .A4) (hq : q.kind = .A4) (n : Nat) (X : Int)
    (h : A4Apart p q) : A4Apart (moved n X p) (moved n X q) := by
  obtain ⟨j, u, hu, big, m⟩ := h
  refine ⟨joined_slide X _ (joined_advance n _ j), u, ?_, big, m⟩
  have kp : (moved n X p).kind = .A4 := (kind_moved _ _ _).trans hp
  have kq : (moved n X q).kind = .A4 := (kind_moved _ _ _).trans hq
  refine up_of_keys _ _ _ _ (rows4 _ kp) (rows4 _ kq) u ?_
  have k := up4 p q hp hq u hu
  unfold moved
  rw [(key_slide _ _ _).1, (key_slide _ _ _).2, (key4 q hq n _).1, (key4 p hp n _).2]
  omega

theorem apart_room (p q : PlacedGlider) (hp : p.kind = .A4) (hq : q.kind = .A4) (h : A4Apart p q) :
    p.hi + 200 ≤ q.lo := by
  obtain ⟨_, u, hu, big, _⟩ := h
  exact room_of_up p q hp hq u hu big

def Spaced4 : List PlacedGlider → Prop
  | [] => True
  | [a] => a.kind = .A4
  | a :: b :: l => a.kind = .A4 ∧ A4Apart a b ∧ Spaced4 (b :: l)

theorem head4 (a : PlacedGlider) (l : List PlacedGlider) (h : Spaced4 (a :: l)) : a.kind = .A4 := by
  cases l with
  | nil => exact h
  | cons b l => exact h.1

theorem kinds4 : ∀ l : List PlacedGlider, Spaced4 l → ∀ g, g ∈ l → g.kind = .A4
  | [], _, _, h => by cases h
  | [a], s, g, h => by
    rw [List.mem_singleton.mp h]; exact s
  | a :: b :: l, s, g, h => by
    rcases List.mem_cons.mp h with e | h
    · rw [e]; exact s.1
    · exact kinds4 (b :: l) s.2.2 g h

theorem spaced4_adv (n : Nat) (X : Int) : ∀ l : List PlacedGlider, Spaced4 l → Spaced4 (l.map (moved n X))
  | [], _ => trivial
  | [a], h => (kind_moved n X a).trans h
  | a :: b :: l, h =>
    ⟨(kind_moved n X a).trans h.1, apart_adv a b h.1 (head4 b l h.2.2) n X h.2.1,
      spaced4_adv n X (b :: l) h.2.2⟩

theorem spaced4_advance (n : Nat) (l : List PlacedGlider) (h : Spaced4 l) : Spaced4 (l.map (advanceN n)) := by
  have e : moved n 0 = advanceN n := funext (moved_zero n)
  rw [← e]
  exact spaced4_adv n 0 l h

theorem spaced4_joined : ∀ l : List PlacedGlider, Spaced4 l → Free.Joined l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: l, h => ⟨h.2.1.1.1, spaced4_joined (b :: l) h.2.2⟩

theorem spaced4_widening : ∀ l : List PlacedGlider, Spaced4 l → Free.Widening 13 l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    have ka : a.kind = .A4 := h.1
    have kb : b.kind = .A4 := head4 b l h.2.2
    refine ⟨⟨?_, fun r _ => ?_⟩, spaced4_widening (b :: l) h.2.2⟩
    · unfold Free.widening
      rw [ka, kb]
      omega
    · have x := apart_adv a b ka kb r 0 h.2.1
      rw [moved_zero, moved_zero] at x
      have := apart_room _ _ ((advanceN_spec r a).1.trans ka) ((advanceN_spec r b).1.trans kb) x
      unfold Free.gap
      omega

theorem spaced4_apart (t : Nat) (l : List PlacedGlider) (h : Spaced4 l) : Free.Apart 13 (l.map (advanceN t)) :=
  Free.apart_widening 13 t l (spaced4_widening l h)

theorem spaced4_flies (l : List PlacedGlider) (h : Spaced4 l) : Free.Flies l := by
  cases l with
  | nil => trivial
  | cons a l =>
    intro n
    exact Free.flight n a l (spaced4_joined _ h) (fun m _ => Check.apart_mono (by omega) _ (spaced4_apart m _ h))

theorem prefix4 : ∀ (A : List PlacedGlider) (x : PlacedGlider), Spaced4 (A ++ [x]) →
    Spaced4 A ∧ x.kind = .A4 ∧ ∀ c, A.getLast? = some c → c.kind = .A4 ∧ A4Apart c x
  | [], x, h => ⟨trivial, h, fun _ e => by cases e⟩
  | [a], x, h => by
    refine ⟨h.1, h.2.2, fun c e => ?_⟩
    have : a = c := Option.some.inj e
    subst this
    exact ⟨h.1, h.2.1⟩
  | a :: b :: A, x, h => by
    obtain ⟨s, k, l⟩ := prefix4 (b :: A) x h.2.2
    refine ⟨⟨h.1, h.2.1, s⟩, k, fun c e => ?_⟩
    rw [List.getLast?_cons_cons] at e
    exact l c e

theorem one4 : ∀ s : Fin GliderKind.A4.returns.T, Quiet.oneB (Quiet.base .A4 s) = true := by decide +kernel

theorem near4E : ∀ s : Fin GliderKind.A4.returns.T, ∀ t : Fin GliderKind.Ebar.returns.T, ∀ g : Fin 9,
    Quiet.nearB (Quiet.base .A4 s) (Quiet.base .Ebar t) g.val = true := by decide +kernel

def Ours (p : PlacedGlider) : Prop := p.kind = .A4 ∨ p.kind = .Ebar

theorem one_quiet (p : PlacedGlider) (h : Ours p) : Quiet.Quiet (rowOf [p]) := by
  rcases h with h | h
  · obtain ⟨s, e⟩ := Quiet.eq_base p _ h
    have q := Quiet.quietB_spec (Quiet.base .A4 s) (Quiet.base .A4 s) [] rfl trivial trivial (one4 s)
    have m := Quiet.quiet_slide p.d [Quiet.base .A4 s] (List.cons_ne_nil _ _) q
    rw [List.map_cons, List.map_nil, ← e] at m
    exact m
  · exact Quiet.one_quiet p (Or.inr h)

theorem glue2 (a : PlacedGlider) (b : PlacedGlider) (r : List PlacedGlider) (h : a.hi + 13 ≤ b.lo)
    (j : Free.Joined (a :: b :: r)) (ap : Free.Apart 0 (a :: b :: r)) (q1 : Quiet.Quiet (rowOf [a]))
    (q2 : Quiet.Quiet (rowOf (b :: r))) : Quiet.Quiet (rowOf (a :: b :: r)) := by
  refine Quiet.quiet_glue _ (rowOf [a]) (rowOf (b :: r)) a.hi b.lo h (fun i hi => ?_) (fun i hi => ?_) q1 q2
  · exact rowOf_before a [] b r i hi
  · exact row_after b r i [] a a rfl ap j hi

theorem pair_quiet (x e : PlacedGlider) (hx : x.kind = .A4) (he : e.kind = .Ebar) (j : Free.Joined [x, e])
    (o : x.hi + 4 ≤ e.lo) : Quiet.Quiet (rowOf [x, e]) := by
  by_cases far : x.hi + 13 ≤ e.lo
  · exact glue2 x e [] far j ⟨by omega, trivial⟩ (one_quiet x (Or.inl hx)) (one_quiet e (Or.inr he))
  · exact Quiet.near_quiet x e .A4 .Ebar hx he near4E j o (by omega)

theorem chain_quiet4 : ∀ l : List PlacedGlider, (∀ g, g ∈ l → Ours g) → Free.Joined l → Free.Apart 13 l →
    Quiet.Quiet (rowOf l)
  | [], _, _, _ => fun j => Check.ether_quiet_at _ j 0 (fun _ _ => rfl)
  | [a], k, _, _ => one_quiet a (k a List.mem_cons_self)
  | a :: b :: r, k, j, o =>
    glue2 a b r o.1 j (Check.apart_mono (by omega) _ o) (one_quiet a (k a List.mem_cons_self))
      (chain_quiet4 (b :: r) (fun g hg => k g (List.mem_cons_of_mem _ hg)) j.2 o.2)

theorem flight4_quiet (x e : PlacedGlider) (hx : x.kind = .A4) (he : e.kind = .Ebar) (right : List PlacedGlider)
    (sr : ∀ g, g ∈ right → g.kind = .A4) (far : ∀ b, right.head? = some b → e.hi + 13 ≤ b.lo)
    (ar : Free.Apart 13 right) (o : x.hi + 4 ≤ e.lo) :
    ∀ A : List PlacedGlider, (∀ g, g ∈ A → g.kind = .A4) → Free.Apart 13 (A ++ [x]) →
      Free.Joined (A ++ x :: e :: right) → Free.Apart 0 (A ++ x :: e :: right) →
      Quiet.Quiet (rowOf (A ++ x :: e :: right))
  | [], _, _, j, ap => by
    have pq : Quiet.Quiet (rowOf [x, e]) := pair_quiet x e hx he ⟨j.1, trivial⟩ o
    cases right with
    | nil => exact pq
    | cons b r =>
      have f := far b rfl
      have rq : Quiet.Quiet (rowOf (b :: r)) := chain_quiet4 _ (fun g hg => Or.inl (sr g hg)) j.2.2 ar
      refine Quiet.quiet_glue _ (rowOf [x, e]) (rowOf (b :: r)) e.hi b.lo f (fun i hi => ?_) (fun i hi => ?_) pq rq
      · exact rowOf_before x [e] b r i hi
      · exact row_after b r i [e] x e rfl ap j hi
  | [a], k, o13, j, ap => by
    have rest := flight4_quiet x e hx he right sr far ar o [] (fun _ h => by cases h) trivial j.2 ap.2
    exact glue2 a x (e :: right) o13.1 j ap (one_quiet a (Or.inl (k a (by simp)))) rest
  | a :: a2 :: A, k, o13, j, ap => by
    have rest := flight4_quiet x e hx he right sr far ar o (a2 :: A)
      (fun g hg => k g (List.mem_cons_of_mem _ hg)) o13.2 j.2 ap.2
    exact glue2 a a2 (A ++ x :: e :: right) o13.1 j ap (one_quiet a (Or.inl (k a (by simp)))) rest

theorem apart4 (x e : PlacedGlider) (right : List PlacedGlider) (h : x.hi ≤ e.lo)
    (k : Free.Apart 0 (e :: right)) :
    ∀ A : List PlacedGlider, Free.Apart 0 (A ++ [x]) → Free.Apart 0 (A ++ x :: e :: right) :=
  apart_glue x e right h k

theorem sides {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (h : Span T eL eR inp out)
    (A B : List PlacedGlider) (j : Free.Joined (A ++ inp ++ B)) (o : Free.Apart 0 (A ++ inp ++ B))
    (hA : Spaced4 A) (hB : Spaced4 B)
    (cA : ∀ t, t ≤ T → ∀ a, A.getLast? = some a → (advanceN t a).hi + 13 ≤ eL t)
    (cB : ∀ t, t ≤ T → ∀ b, B.head? = some b → eR t + 13 ≤ (advanceN t b).lo) :
    ∀ t, t ≤ T → Quiet.Quiet (evolve t (rowOf (A ++ inp ++ B))) := by
  intro t ht
  have F := (frame h A B j o (spaced4_flies A hA) (spaced4_flies B hB)
    (fun s _ => Check.apart_mono (by omega) _ (spaced4_apart s A hA))
    (Check.apart_mono (by omega) _ (spaced4_apart T B hB))
    (fun s hs a ha => by have := cA s hs a ha; omega) (fun s hs b hb => by have := cB s hs b hb; omega)).2.2.2
  have jAi : Free.Joined (A ++ inp) := Quiet.joined_left _ B j
  have oAi : Free.Apart 0 (A ++ inp) := Quiet.apart_left _ _ B o
  have G := (frame h A [] (by rwa [List.append_nil]) (by rwa [List.append_nil]) (spaced4_flies A hA) trivial
    (fun s _ => Check.apart_mono (by omega) _ (spaced4_apart s A hA)) trivial
    (fun s hs a ha => by have := cA s hs a ha; omega) (fun _ _ _ e => by cases e)).2.2.2
  simp only [List.append_nil] at G
  have qA : Quiet.Quiet (rowOf (A.map (advanceN t))) :=
    chain_quiet4 _ (fun g hg => Or.inl (kinds4 _ (spaced4_advance t A hA) g hg))
      (spaced4_joined _ (spaced4_advance t A hA)) (spaced4_apart t A hA)
  have qB : Quiet.Quiet (rowOf (B.map (advanceN t))) :=
    chain_quiet4 _ (fun g hg => Or.inl (kinds4 _ (spaced4_advance t B hB) g hg))
      (spaced4_joined _ (spaced4_advance t B hB)) (spaced4_apart t B hB)
  have order := h.edgesOrdered t ht
  have left : Quiet.Quiet (evolve t (rowOf (A ++ inp))) := by
    rcases List.eq_nil_or_concat A with nil | ⟨A1, z, split⟩
    · subst nil
      exact h.quiet t ht
    rw [List.concat_eq_append] at split
    have lz : A.getLast? = some z := by rw [split]; simp
    have c := cA t ht z lz
    refine Quiet.quiet_glue _ (rowOf (A.map (advanceN t))) (evolve t (rowOf inp)) (advanceN t z).hi (eL t) c
      (fun i hi => (G t ht i).1 z lz hi) (fun i hi => ?_) qA (h.quiet t ht)
    exact (G t ht i).2.1 (fun w e => by
      rw [lz] at e
      cases e
      exact hi) (fun _ e => by cases e)
  cases B with
  | nil => rw [List.append_nil]; exact left
  | cons b B1 =>
    have c := cB t ht b rfl
    refine Quiet.quiet_glue _ (evolve t (rowOf (A ++ inp))) (rowOf ((b :: B1).map (advanceN t))) (eR t)
      (advanceN t b).lo c (fun i hi => ?_) (fun i hi => (F t ht i).2.2 b rfl hi) left qB
    rcases List.eq_nil_or_concat A with nil | ⟨A1, z, split⟩
    · subst nil
      exact (F t ht i).2.1 (fun _ e => by cases e) (fun w e => by
        have : b = w := Option.some.inj e
        subst this
        exact hi)
    rw [List.concat_eq_append] at split
    have lz : A.getLast? = some z := by rw [split]; simp
    have cz := cA t ht z lz
    by_cases cl : i < eL t
    · rw [(F t ht i).1 z lz cl, (G t ht i).1 z lz cl]
    · have big : ∀ w, A.getLast? = some w → (advanceN t w).hi ≤ i := by
        intro w e
        rw [lz] at e
        cases e
        omega
      rw [(F t ht i).2.1 big (fun w e => by
        have : b = w := Option.some.inj e
        subst this
        exact hi), (G t ht i).2.1 big (fun _ e => by cases e)]

def lastBig (d : Int) (c e0 : PlacedGlider) (n : Nat) : Nat :=
  ((List.range n).filter fun m => decide (d ≤ Free.gap c e0 m)).getLast?.getD 0

def lateB (d : Int) : Nat → PlacedGlider → PlacedGlider → Bool
  | 0, _, _ => true
  | n + 1, x, y => decide (y.lo - x.hi < d) && lateB d n x.advance y.advance

theorem late_spec (c e0 : PlacedGlider) (d : Int) (m0 : Nat) (w : Free.widening c e0 ≤ 0)
    (h : lateB d (Free.period c e0) (advanceN (m0 + 1) c) (advanceN (m0 + 1) e0) = true) (m : Nat) (hm : m0 < m) :
    Free.gap c e0 m < d := by
  have spec : ∀ (n : Nat) (x y : PlacedGlider), lateB d n x y = true → ∀ r, r < n → Free.gap x y r < d := by
    intro n
    induction n with
    | zero => intro _ _ _ r hr; exact absurd hr (Nat.not_lt_zero r)
    | succ n ih =>
      intro x y hb r hr
      simp only [lateB, Bool.and_eq_true, decide_eq_true_eq] at hb
      cases r with
      | zero => exact hb.1
      | succ r => exact ih x.advance y.advance hb.2 r (by omega)
  have z := spec _ _ _ h ((m - (m0 + 1)) % Free.period c e0) (Nat.mod_lt _ (Free.period_pos c e0))
  have sh : Free.gap (advanceN (m0 + 1) c) (advanceN (m0 + 1) e0) ((m - (m0 + 1)) % Free.period c e0) =
      Free.gap c e0 (m0 + 1 + (m - (m0 + 1)) % Free.period c e0) := by
    unfold Free.gap
    rw [← advanceN_plus, ← advanceN_plus, Nat.add_comm (_ % _) (m0 + 1)]
  rw [sh] at z
  have g := Free.gap_periods c e0 (m0 + 1 + (m - (m0 + 1)) % Free.period c e0) ((m - (m0 + 1)) / Free.period c e0)
  have s := Nat.mod_add_div (m - (m0 + 1)) (Free.period c e0)
  rw [Nat.mul_comm] at s
  rw [show m0 + 1 + (m - (m0 + 1)) % Free.period c e0 + (m - (m0 + 1)) / Free.period c e0 * Free.period c e0 = m by
    omega] at g
  have y := Int.mul_nonneg (Int.natCast_nonneg ((m - (m0 + 1)) / Free.period c e0))
    (show 0 ≤ -Free.widening c e0 by omega)
  rw [Int.mul_neg] at y
  omega

structure Start (c e0 : PlacedGlider) (d : Int) (m0 : Nat) : Prop where
  ck : c.kind = .A4
  ek : e0.kind = .Ebar
  joined : Free.Joined [c, e0]
  clear : ∀ k, k ≤ Free.period c e0 → 4 ≤ Free.gap c e0 k
  flies : ∀ k, k ≤ m0 → 4 ≤ Free.gap c e0 k
  late : ∀ m, m0 < m → Free.gap c e0 m < d

theorem enter {c e0 : PlacedGlider} {d : Int} {m0 : Nat} (st : Start c e0 d m0) (x e : PlacedGlider)
    (kx : x.kind = .A4) (ke : e.kind = .Ebar) (j : Free.Joined [x, e]) (u u0 : Int)
    (hu : upBetween 0 x e = some u) (hu0 : upBetween 0 c e0 = some u0) (same : u % 6 = u0 % 6)
    (near : x.hi + d ≤ e.lo) (_order : x.hi ≤ e.lo) :
    ∃ n m : Nat, ∃ X : Int, (n = 0 ∨ m = 0) ∧ m ≤ m0 ∧
      advanceN n x = Meeting.slide X (advanceN m c) ∧ advanceN n e = Meeting.slide X (advanceN m e0) ∧
      (n ≠ 0 → ∀ k, k ≤ n → (advanceN k x).hi + 4 ≤ (advanceN k e).lo) := by
  have z0 : ∀ p : PlacedGlider, advanceN 0 p = p := fun _ => rfl
  have pA : (kindPeriod .A4).1 = 0 ∧ (kindPeriod .A4).2 = 1 := by decide +kernel
  have six : (kindPeriod .Ebar).1.natAbs = 6 := by decide +kernel
  have reads : ∀ (p q : PlacedGlider), p.kind = .A4 → q.kind = .Ebar → ∀ v, upBetween 0 p q = some v →
      Reads p q (v, 0) := by
    intro p q kp kq v hv
    refine ⟨fun _ => hv, fun r => ?_⟩
    rw [kp] at r
    exact absurd r.1 (by simp [sideCols])
  have hx : HasReading x.kind := by rw [kx]; exact Or.inl (by rw [rowsA_eq]; rfl)
  have he : HasReading e.kind := by rw [ke]; exact Or.inl rfl
  have sp : SamePair (kindPeriod x.kind) (kindPeriod e.kind) (u, 0) (u0, 0) := by
    rw [kx, ke]
    have div : (kindPeriod .Ebar).1 ∣ u0 - u := by
      apply Int.natAbs_dvd.mp
      rw [six]
      show (6 : Int) ∣ u0 - u
      omega
    obtain ⟨β, c1⟩ := div
    refine ⟨-(β * (kindPeriod .Ebar).2), β, ?_, ?_⟩
    · show u0 - u = _ * (kindPeriod .A4).1 + _
      rw [pA.1, Int.mul_zero, Int.zero_add, c1, Int.mul_comm]
    · show (0 : Int) - 0 = _ * (kindPeriod .A4).2 + _
      rw [pA.2, Int.mul_one]
      omega
  obtain ⟨n, m, X, h0, ex, ey⟩ := Meeting.head_times x e c e0 (st.ck.trans kx.symm) (st.ek.trans ke.symm) hx he j.1
    st.joined.1 (u, 0) (u0, 0) (reads x e kx ke u hu) (reads c e0 st.ck st.ek u0 hu0) sp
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
      have small := st.late m (by omega)
      have g := Meeting.gap_of_slid c e0 x e m 0 (-X) gx gy
      rw [Nat.add_zero] at g
      rw [g] at small
      unfold Free.gap at small
      rw [z0, z0] at small
      omega
    exact ⟨0, m, X, Or.inl rfl, short, ex, ey, fun q => absurd rfl q⟩
  · have mz : m = 0 := by omega
    subst mz
    rw [z0] at ex ey
    have cl : Free.widening x e ≤ 0 := by
      unfold Free.widening
      rw [kx, ke]
      decide +kernel
    have P : Free.period x e = Free.period c e0 := by
      unfold Free.period
      rw [kx, ke, st.ck, st.ek]
    refine ⟨n, 0, X, Or.inr rfl, Nat.zero_le _, ex, ey, fun _ k hk => ?_⟩
    have := Meeting.far_closing x e n cl (fun j hj => by
      rw [Meeting.gap_of_slid x e c e0 n j X ex ey]
      exact st.clear j (by omega)) k hk
    unfold Free.gap at this
    omega

structure Margins (c : PlacedGlider) (T : Nat) (eL : Nat → Int) : Prop where
  left : ∀ s, s ≤ T → (advanceN s c).hi + 13 ≤ eL s + 200

def leftB (c : PlacedGlider) (es : List (Int × Int)) : Bool :=
  es.zipIdx.all fun p => decide ((advanceN p.2 c).hi + 13 ≤ p.1.1 + 200)

def rightB (g : PlacedGlider) (es : List (Int × Int)) : Bool :=
  es.zipIdx.all fun p => decide (p.1.2 + 13 ≤ (advanceN p.2 g).lo + 200)

theorem leftB_spec (c : PlacedGlider) (d : Check.Data) (h : leftB c d.edges = true)
    (len : d.edges.length = d.T + 1) (s : Nat) (hs : s ≤ d.T) : (advanceN s c).hi + 13 ≤ edgeL d s + 200 := by
  have hl : s < d.edges.length := by omega
  have m : (d.edges[s], s) ∈ d.edges.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hl
  have x := of_decide_eq_true (List.all_eq_true.mp h _ m)
  have e : edgeL d s = (d.edges[s]).1 := by unfold edgeL; rw [List.getElem?_eq_getElem hl]; rfl
  rw [e]
  exact x

theorem rightB_spec (g : PlacedGlider) (d : Check.Data) (h : rightB g d.edges = true)
    (len : d.edges.length = d.T + 1) (s : Nat) (hs : s ≤ d.T) : edgeR d s + 13 ≤ (advanceN s g).lo + 200 := by
  have hl : s < d.edges.length := by omega
  have m : (d.edges[s], s) ∈ d.edges.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hl
  have x := of_decide_eq_true (List.all_eq_true.mp h _ m)
  have e : edgeR d s = (d.edges[s]).2 := by unfold edgeR; rw [List.getElem?_eq_getElem hl]; rfl
  rw [e]
  exact x

namespace Cross

open CrossA4

def T : Nat := run.T

def bb : Nat := (e'.t + 30 * run.T - e.t - run.T) % 30
def aa : Nat := (a'.t + 3 * run.T - a.t - run.T) % 3
def Z : Int := e'.d - (advanceN (run.T + bb) e).d
def Y : Int := a'.d - (advanceN (run.T + aa) a).d

theorem e_out : advanceN run.T (moved bb Z e) = e' :=
  Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem a_out : advanceN run.T (moved aa Y a) = a' :=
  Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

def dist : Int := e.lo - a.hi

def m0 : Nat := lastBig dist a e (run.T + 1)

theorem st0 : Start a e dist m0 :=
  { ck := by decide +kernel, ek := by decide +kernel, joined := joined_spec _ (by decide +kernel),
    clear := fun k hk => by
      have g : gapsB 4 (Free.period a e + 1) a e = true := by decide +kernel
      exact gaps_spec 4 _ a e g k (by omega),
    flies := fun k hk => by
      have g : gapsB 4 (m0 + 1) a e = true := by decide +kernel
      exact gaps_spec 4 _ a e g k (by omega),
    late := fun m hm => late_spec a e dist m0 (by decide +kernel) (by decide +kernel) m hm }

theorem short : m0 ≤ run.T := by decide +kernel

theorem len : run.edges.length = run.T + 1 := by decide +kernel

theorem up0 : Up a e 0 := up_of _ _ _ (by decide +kernel)

theorem left_ok : leftB a run.edges = true := by decide +kernel

theorem right_ok : rightB (moved aa Y a) run.edges = true := by decide +kernel

theorem room : (advanceN run.T a).hi + dist ≤ e'.lo + 200 := by decide +kernel

theorem behind (t : Nat) : (advanceN t e').hi + 13 ≤ (advanceN t a').lo := by
  have g : gapsB 13 (Free.period e' a') e' a' = true := by decide +kernel
  have := Free.gap_widening 13 e' a' (by decide +kernel) (fun r hr => gaps_spec 13 _ e' a' g r hr) t
  unfold Free.gap at this
  omega

theorem reading : (kl (moved bb Z e) rowsE - kl a rowsA + 14 * 5) % 84 = 0 := by
  have h : ((sideRows .A4).map fun o => (3 * (moved bb Z e).d + 2 * ((moved bb Z e).t : Int) + rowsE.1 -
      (3 * a.d + 2 * (a.t : Int) + o.1) + 70) % 84) = some 0 := by
    set_option maxRecDepth 100000 in decide +kernel
  rw [rowsA_eq] at h
  simp only [Option.map_some, Option.some.injEq] at h
  unfold kl Meeting.leftKey
  omega

end Cross

open Cross CrossA4 in
theorem pass_one (A : List PlacedGlider) (x e : PlacedGlider) (right : List PlacedGlider)
    (sL : Spaced4 (A ++ [x])) (sR : Spaced4 right) (ke : e.kind = .Ebar)
    (J : Free.Joined (A ++ x :: e :: right)) (ap : Free.Apart 0 (e :: right))
    (up : Up x e 0) (near : x.hi + Cross.dist ≤ e.lo) (order : x.hi ≤ e.lo)
    (far : ∀ b, right.head? = some b → ∀ t, (advanceN t e).hi + 13 ≤ (advanceN t b).lo)
    (junc : ∀ b, right.head? = some b → A4Apart (moved Cross.aa Cross.Y x) b) :
    ∃ S eL' eR', Span S eL' eR' (A ++ x :: e :: right)
        ((A ++ moved Cross.bb Cross.Z e :: moved Cross.aa Cross.Y x :: right).map (advanceN S)) ∧
      Spaced4 (A.map (advanceN S)) ∧ Spaced4 ((moved Cross.aa Cross.Y x :: right).map (advanceN S)) ∧
      Free.Apart 0 (advanceN S (moved Cross.bb Cross.Z e) :: (moved Cross.aa Cross.Y x :: right).map (advanceN S)) ∧
      (∀ c, (A.map (advanceN S)).getLast? = some c → Up c (advanceN S (moved Cross.bb Cross.Z e)) 0 ∧
        c.hi + Cross.dist ≤ (advanceN S (moved Cross.bb Cross.Z e)).lo ∧
        A4Apart (moved Cross.aa Cross.Y c) (advanceN S (moved Cross.aa Cross.Y x))) ∧
      (∀ b, ((moved Cross.aa Cross.Y x :: right).map (advanceN S)).head? = some b →
        ∀ t, (advanceN t (advanceN S (moved Cross.bb Cross.Z e))).hi + 13 ≤ (advanceN t b).lo) := by
  obtain ⟨sA, kx, lastA⟩ := prefix4 A x sL
  obtain ⟨u, hu, hu6⟩ := up
  have Jxe : Free.Joined (x :: e :: right) := joined_suffix _ A J
  obtain ⟨u0, hu0, hu06⟩ := up0
  obtain ⟨n, m, X, h0, short0, ex, ey, wide⟩ :=
    enter st0 x e kx ke ⟨Jxe.1, trivial⟩ u u0 hu hu0 (by omega) near order
  have z0 : ∀ p : PlacedGlider, advanceN 0 p = p := fun _ => rfl
  have hm : m ≤ run.T := Nat.le_trans short0 Cross.short
  have kxn : (advanceN n x).kind = .A4 := (advanceN_spec n x).1.trans kx
  have ken : (advanceN n e).kind = .Ebar := (advanceN_spec n e).1.trans ke
  have An : Spaced4 (A.map (advanceN n)) := spaced4_advance n A sA
  have kxm : (moved aa Y x).kind = .A4 := (kind_moved _ _ _).trans kx
  have sB : Spaced4 (moved aa Y x :: right) := by
    cases right with
    | nil => exact kxm
    | cons b l => exact ⟨kxm, junc b rfl, sR⟩
  have Bn : Spaced4 (right.map (advanceN n)) := spaced4_advance n right sR
  have shape : A.map (advanceN n) ++ [advanceN n x, advanceN n e] ++ right.map (advanceN n) =
      (A ++ x :: e :: right).map (advanceN n) := by simp
  have rightApart : ∀ k, Free.Apart 0 ((e :: right).map (advanceN k)) := by
    intro k
    cases right with
    | nil => trivial
    | cons b l =>
      have f := far b rfl k
      exact ⟨by omega, Check.apart_mono (by omega) _ (spaced4_apart k _ sR)⟩
  have pairAt : ∀ k, k ≤ n → (advanceN k x).hi ≤ (advanceN k e).lo ∧ (n ≠ 0 → (advanceN k x).hi + 4 ≤ (advanceN k e).lo) := by
    intro k hk
    by_cases nz : n = 0
    · have k0 : k = 0 := by omega
      subst k0
      exact ⟨order, fun q => absurd nz q⟩
    · have := wide nz k hk
      exact ⟨by omega, fun _ => this⟩
  have order_k : ∀ k, k ≤ n → Free.Apart 0 ((A ++ x :: e :: right).map (advanceN k)) := by
    intro k hk
    rw [List.map_append, List.map_cons, List.map_cons]
    have lastk : ((A ++ [x]).map (advanceN k)) = A.map (advanceN k) ++ [advanceN k x] := by simp
    exact apart4 _ _ _ (pairAt k hk).1 (rightApart k) _
      (by rw [← lastk]; exact Check.apart_mono (by omega) _ (spaced4_apart k _ sL))
  have rep : FliesFor m [a, CrossA4.e] := by
    intro k hk
    exact Free.flight k a [CrossA4.e] st0.joined (fun q hq => ⟨by
      have := st0.flies q (by omega)
      unfold Free.gap at this
      omega, trivial⟩)
  have Jn : Free.Joined [advanceN n x, advanceN n e] := joined_advance n [x, e] ⟨Jxe.1, trivial⟩
  obtain ⟨eL', eR', M, E⟩ := transport0 meets [advanceN n x, advanceN n e] m X Jn
    ⟨by have := (pairAt n (Nat.le_refl _)).1; omega, trivial⟩ rep hm (by rw [ex, ey]; rfl)
  have outs : [e', a'].map (Meeting.slide X) =
      [advanceN (run.T - m) (moved bb Z (advanceN n e)), advanceN (run.T - m) (moved aa Y (advanceN n x))] := by
    rw [← e_out, ← a_out, ex, ey, moved_after bb Z X m run.T hm, moved_after aa Y X m run.T hm]
    rfl
  rw [outs] at M
  have nearLeft : ∀ t, t ≤ run.T - m → ∀ z, (A.map (advanceN n)).getLast? = some z →
      (advanceN t z).hi + 13 ≤ eL' t := by
    intro t ht c2n hc2n
    rw [List.getLast?_map, Option.map_eq_some_iff] at hc2n
    obtain ⟨c2, hc2, rfl⟩ := hc2n
    obtain ⟨k2, a2⟩ := lastA c2 hc2
    have x1 := apart_adv c2 x k2 kx n 0 a2
    rw [moved_zero, moved_zero] at x1
    have x2 := apart_adv _ _ ((advanceN_spec n c2).1.trans k2) kxn t 0 x1
    rw [moved_zero, moved_zero] at x2
    have r := apart_room _ _ ((advanceN_spec t _).1.trans ((advanceN_spec n c2).1.trans k2))
      ((advanceN_spec t _).1.trans kxn) x2
    have eq : (advanceN t (advanceN n x)).lo = (advanceN (m + t) a).lo + X := by
      rw [ex, advanceN_slide, ← advanceN_plus, slide_lo, Nat.add_comm t m]
    have l := leftB_spec a run left_ok len (m + t) (by omega)
    have lh := lo_hi (advanceN (m + t) a)
    rw [(E t ht).1]
    omega
  have nearRight : ∀ t, t ≤ run.T - m → ∀ z, (right.map (advanceN n)).head? = some z →
      eR' t + 13 ≤ (advanceN t z).lo := by
    intro t ht bn hbn
    rw [List.head?_map, Option.map_eq_some_iff] at hbn
    obtain ⟨b0, hb0, rfl⟩ := hbn
    have kb : b0.kind = .A4 := by
      cases right with
      | nil => cases hb0
      | cons b1 l =>
        have : b1 = b0 := Option.some.inj hb0
        subst this
        exact head4 b1 l sR
    have x1 := apart_adv _ _ kxm kb n 0 (junc b0 hb0)
    rw [moved_zero, moved_zero, moved_advanceN] at x1
    have kmn : (moved aa Y (advanceN n x)).kind = .A4 := (kind_moved _ _ _).trans kxn
    have x2 := apart_adv _ _ kmn ((advanceN_spec n b0).1.trans kb) t 0 x1
    rw [moved_zero, moved_zero] at x2
    have r := apart_room _ _ ((advanceN_spec t _).1.trans kmn)
      ((advanceN_spec t _).1.trans ((advanceN_spec n b0).1.trans kb)) x2
    have eq : (advanceN t (moved aa Y (advanceN n x))).hi = (advanceN (m + t) (moved aa Y a)).hi + X := by
      rw [ex, moved_slide, advanceN_slide, slide_hi, ← moved_advanceN aa Y m, ← advanceN_plus,
        show t + m = m + t by omega]
    have l := rightB_spec _ run right_ok len (m + t) (by omega)
    have lh := lo_hi (advanceN (m + t) (moved aa Y a))
    rw [(E t ht).2]
    omega
  have crossingQuiet : ∀ t, t ≤ run.T - m → Quiet.Quiet (evolve t (rowOf (A.map (advanceN n) ++
      [advanceN n x, advanceN n e] ++ right.map (advanceN n)))) :=
    sides M.span _ _ (by rw [shape]; exact joined_advance n _ J) (by rw [shape]; exact order_k n (Nat.le_refl _))
      An Bn nearLeft nearRight
  have quietRow : ∀ k, k ≤ n → Quiet.Quiet (rowOf ((A ++ x :: e :: right).map (advanceN k))) := by
    intro k hk
    by_cases nz : n = 0
    · have kn : k = n := by omega
      rw [kn, ← shape]
      exact crossingQuiet 0 (Nat.zero_le _)
    have w := (pairAt k hk).2 nz
    have s : (A ++ x :: e :: right).map (advanceN k) =
        A.map (advanceN k) ++ advanceN k x :: advanceN k e :: right.map (advanceN k) := by simp
    have jk := joined_advance k _ J
    have ok := order_k k hk
    rw [s] at jk ok ⊢
    have lastk : ((A ++ [x]).map (advanceN k)) = A.map (advanceN k) ++ [advanceN k x] := by simp
    refine flight4_quiet _ _ ((advanceN_spec k x).1.trans kx) ((advanceN_spec k e).1.trans ke) _
      (kinds4 _ (spaced4_advance k right sR)) (fun b hb => ?_) (spaced4_apart k right sR) w _
      (kinds4 _ (spaced4_advance k A sA)) (by rw [← lastk]; exact spaced4_apart k _ sL) jk ok
    rw [List.head?_map, Option.map_eq_some_iff] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact far b0 hb0 k
  have flown : FliesFor n (A ++ x :: e :: right) := by
    intro k hk
    by_cases nz : n = 0
    · have k0 : k = 0 := by omega
      subst k0
      have id0 : (A ++ x :: e :: right).map (advanceN 0) = A ++ x :: e :: right := List.map_id' _
      rw [id0]
      rfl
    have all4 : ∀ q, q ≤ k → Free.Apart 4 ((A ++ x :: e :: right).map (advanceN q)) := by
      intro q hq
      rw [List.map_append, List.map_cons, List.map_cons]
      have lastq : ((A ++ [x]).map (advanceN q)) = A.map (advanceN q) ++ [advanceN q x] := by simp
      refine apart_glue4 _ _ _ ((pairAt q (by omega)).2 nz) ?_ _
        (by rw [← lastq]; exact Check.apart_mono (by omega) _ (spaced4_apart q _ sL))
      cases right with
      | nil => trivial
      | cons b l =>
        have f := far b rfl q
        exact ⟨by omega, Check.apart_mono (by omega) _ (spaced4_apart q _ sR)⟩
    cases hA : A ++ x :: e :: right with
    | nil => simp at hA
    | cons g l =>
      rw [hA] at all4 J
      exact Free.flight k g l J all4
  obtain ⟨eLf, eRf, pre⟩ := flight_span (A ++ x :: e :: right) (by simp) J n flown order_k quietRow
  obtain ⟨eLm, eRm, F⟩ := frame_span M.span (A.map (advanceN n)) (right.map (advanceN n))
    (by rw [shape]; exact joined_advance n _ J) (by rw [shape]; exact order_k n (Nat.le_refl _))
    (spaced4_flies _ An) (spaced4_flies _ Bn) (spaced4_joined _ Bn)
    (fun t _ => Check.apart_mono (by omega) _ (spaced4_apart t _ An))
    (fun t _ => Check.apart_mono (by omega) _ (spaced4_apart t _ Bn))
    (fun t ht z hz => by have := nearLeft t ht z hz; omega)
    (fun t ht z hz => by have := nearRight t ht z hz; omega) crossingQuiet
  have S : ∀ p : PlacedGlider, advanceN (run.T - m + n) p = advanceN (run.T - m) (advanceN n p) :=
    fun p => advanceN_plus _ _ p
  have Sm : ∀ (i : Nat) (V : Int) (p : PlacedGlider),
      advanceN (run.T - m + n) (moved i V p) = advanceN (run.T - m) (moved i V (advanceN n p)) := by
    intro i V p
    rw [S, moved_advanceN i V n]
  have mm : ∀ l : List PlacedGlider,
      l.map (advanceN (run.T - m + n)) = (l.map (advanceN n)).map (advanceN (run.T - m)) :=
    fun l => map_advanceN_plus _ _ l
  have result : (A.map (advanceN n)).map (advanceN (run.T - m)) ++
        [advanceN (run.T - m) (moved bb Z (advanceN n e)), advanceN (run.T - m) (moved aa Y (advanceN n x))] ++
        (right.map (advanceN n)).map (advanceN (run.T - m)) =
      (A ++ moved bb Z e :: moved aa Y x :: right).map (advanceN (run.T - m + n)) := by
    rw [List.map_append, List.map_cons, List.map_cons, ← mm, ← mm, Sm, Sm]
    simp
  rw [result, shape] at F
  obtain ⟨eL'', eR'', whole, _⟩ := Span.seq pre F
  generalize hS : run.T - m + n = St at whole S Sm mm
  have eE : advanceN St (moved bb Z e) = Meeting.slide X e' := by
    rw [Sm, ← e_out, ey, moved_after bb Z X m run.T hm]
  have eA : advanceN St (moved aa Y x) = Meeting.slide X a' := by
    rw [Sm, ← a_out, ex, moved_after aa Y X m run.T hm]
  have adv : ∀ l : List PlacedGlider, Spaced4 l → Spaced4 (l.map (advanceN St)) := fun l h => spaced4_advance _ l h
  refine ⟨_, eL'', eR'', whole, adv A sA, adv _ sB, ?_, fun c hc => ?_, fun b hb t => ?_⟩
  · refine ⟨?_, Check.apart_mono (by omega) _ (spaced4_apart _ _ sB)⟩
    have := behind 0
    have z1 : ∀ p : PlacedGlider, advanceN 0 p = p := fun _ => rfl
    rw [z1, z1] at this
    rw [eE, eA, slide_hi, slide_lo]
    omega
  · rw [List.getLast?_map, Option.map_eq_some_iff] at hc
    obtain ⟨c2, hc2, rfl⟩ := hc
    obtain ⟨k2, a2⟩ := lastA c2 hc2
    have k2S : (advanceN St c2).kind = .A4 := (advanceN_spec _ c2).1.trans k2
    have keS : (advanceN St (moved bb Z e)).kind = .Ebar :=
      (advanceN_spec _ _).1.trans ((kind_moved _ _ _).trans ke)
    refine ⟨?_, ?_, ?_⟩
    · have k1 := up4 c2 x k2 kx
      obtain ⟨_, v, hv, _, hv6⟩ := a2
      have kv := k1 v hv
      have w := rowsA_width
      have krl : ∀ g : PlacedGlider, kr g rowsA = kl g rowsA + 30 := by
        intro g
        unfold kr kl Meeting.leftKey Meeting.rightKey
        omega
      have me : (moved bb Z e).kind = .Ebar := (kind_moved _ _ _).trans ke
      obtain ⟨q1, h1⟩ := keyE (moved bb Z e) me St rowsE
      have h2 := (key4 c2 k2 St rowsA).2
      have inv : (kl (moved bb Z e) rowsE - kl x rowsA + 70) % 84 = 0 := by
        have r := Cross.reading
        have eb0 : CrossA4.e.kind = .Ebar := st0.ek
        have me0 : (moved bb Z CrossA4.e).kind = .Ebar := (kind_moved _ _ _).trans eb0
        have mn : advanceN n (moved bb Z e) = Meeting.slide X (advanceN m (moved bb Z CrossA4.e)) := by
          rw [moved_advanceN, ey, moved_slide, ← moved_advanceN]
        obtain ⟨p1, g1⟩ := keyE (moved bb Z e) me n rowsE
        obtain ⟨p2, g2⟩ := keyE (moved bb Z CrossA4.e) me0 m rowsE
        have g3 := (key4 x kx n rowsA).1
        have g4 := (key4 a st0.ck m rowsA).1
        rw [mn, (key_slide _ _ _).1, g2] at g1
        rw [ex, (key_slide _ _ _).1, g4] at g3
        omega
      have need : (kl (advanceN St (moved bb Z e)) rowsE - kr (advanceN St c2) rowsA) % 84 = 0 := by
        rw [h1, h2, krl c2]
        have := krl c2
        have := krl x
        omega
      refine ⟨(kl (advanceN St (moved bb Z e)) rowsE - kr (advanceN St c2) rowsA) / 14, ?_, by omega⟩
      exact up_of_keys _ _ _ _ (rows4 _ k2S) (rowsEbar _ keS) _ (by omega)
    · have x1 := apart_adv c2 x k2 kx n 0 a2
      rw [moved_zero, moved_zero] at x1
      have x2 := apart_adv _ _ ((advanceN_spec n c2).1.trans k2) kxn (run.T - m) 0 x1
      rw [moved_zero, moved_zero] at x2
      have r := apart_room _ _ ((advanceN_spec (run.T - m) _).1.trans ((advanceN_spec n c2).1.trans k2))
        ((advanceN_spec (run.T - m) _).1.trans kxn) x2
      have eq : (advanceN (run.T - m) (advanceN n x)).lo = (advanceN run.T a).lo + X := by
        rw [ex, advanceN_slide, ← advanceN_plus, slide_lo, show run.T - m + m = run.T by omega]
      have lh := lo_hi (advanceN run.T a)
      have rm := Cross.room
      rw [S, eE, slide_lo]
      omega
    · have y1 := apart_adv c2 x k2 kx aa Y a2
      have y2 := apart_adv _ _ ((kind_moved _ _ _).trans k2) kxm St 0 y1
      rw [moved_zero, moved_zero] at y2
      rwa [moved_advanceN aa Y St c2] at y2
  · have : advanceN St (moved aa Y x) = b := Option.some.inj hb
    subst this
    have := behind t
    rw [eE, eA, advanceN_slide, advanceN_slide, slide_hi, slide_lo]
    omega

open Cross in
theorem passing : ∀ (n : Nat) (left : List PlacedGlider) (e : PlacedGlider) (right : List PlacedGlider),
    left.length = n → Spaced4 left → Spaced4 right → e.kind = .Ebar → Free.Joined (left ++ e :: right) →
    Free.Apart 0 (e :: right) →
    (∀ x, left.getLast? = some x → Up x e 0 ∧ x.hi + Cross.dist ≤ e.lo) →
    (∀ b, right.head? = some b → ∀ t, (advanceN t e).hi + 13 ≤ (advanceN t b).lo) →
    (∀ x b, left.getLast? = some x → right.head? = some b → A4Apart (moved aa Y x) b) →
    Free.Apart 0 (left ++ e :: right) →
    ∃ S eL' eR', Span S eL' eR' (left ++ e :: right)
      ((crossed bb Z n e :: (left.map (moved aa Y) ++ right)).map (advanceN S)) := by
  intro n
  induction n with
  | zero =>
    intro left e right len _ sR ke J ap _ far _ whole
    have : left = [] := List.eq_nil_of_length_eq_zero len
    subst this
    have id0 : ∀ l : List PlacedGlider, l.map (advanceN 0) = l := fun l => List.map_id' l
    have flies : FliesFor 0 (e :: right) := by
      intro k hk
      have k0 : k = 0 := by omega
      subst k0
      rw [id0]
      rfl
    have q : Quiet.Quiet (rowOf (e :: right)) := by
      cases right with
      | nil => exact one_quiet e (Or.inr ke)
      | cons b l =>
        have f := far b rfl 0
        exact glue2 e b l f J ap (one_quiet e (Or.inr ke))
          (chain_quiet4 _ (fun g hg => Or.inl (kinds4 _ sR g hg)) J.2 (by
            have := spaced4_apart 0 _ sR
            rwa [id0] at this))
    obtain ⟨eL', eR', s⟩ := flight_span (e :: right) (List.cons_ne_nil _ _) J 0 flies
      (fun k hk => by
        have k0 : k = 0 := by omega
        subst k0
        rw [id0]
        exact ap)
      (fun k hk => by
        have k0 : k = 0 := by omega
        subst k0
        rw [id0]
        exact q)
    exact ⟨0, eL', eR', s⟩
  | succ n ih =>
    intro left e right len sL sR ke J ap near far junc whole
    rcases List.eq_nil_or_concat left with nil | ⟨A, x, split⟩
    · subst nil
      cases len
    rw [List.concat_eq_append] at split
    subst split
    have lenA : A.length = n := by simpa using len
    have sh : (A ++ [x]) ++ e :: right = A ++ x :: e :: right := by simp
    obtain ⟨up, nr⟩ := near x (by simp)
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
      have := app A (sh ▸ whole)
      omega
    obtain ⟨S, eL1, eR1, first, sA, sB, apn, nearn, farn⟩ := pass_one A x e right sL sR ke (sh ▸ J) ap up nr xe far
      (fun b hb => junc x b (by simp) hb)
    have shape : (A ++ moved bb Z e :: moved aa Y x :: right).map (advanceN S) =
        A.map (advanceN S) ++ advanceN S (moved bb Z e) :: (moved aa Y x :: right).map (advanceN S) := by simp
    have com : (A.map (advanceN S)).map (moved aa Y) = (A.map (moved aa Y)).map (advanceN S) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro p _
      exact (moved_advanceN aa Y S p).symm
    have J' := first.outJoined
    have O' := first.outOrder
    rw [shape] at J' O'
    obtain ⟨S', eL2, eR2, rest⟩ := ih (A.map (advanceN S)) (advanceN S (moved bb Z e))
      ((moved aa Y x :: right).map (advanceN S)) (by simpa using lenA) sA sB
      ((advanceN_spec _ _).1.trans ((kind_moved _ _ _).trans ke)) J' apn
      (fun c hc => ⟨(nearn c hc).1, (nearn c hc).2.1⟩) farn
      (fun c b hc hb => by
        have : advanceN S (moved aa Y x) = b := Option.some.inj hb
        subst this
        exact (nearn c hc).2.2) O'
    have result : (crossed bb Z n (advanceN S (moved bb Z e)) ::
          ((A.map (advanceN S)).map (moved aa Y) ++ (moved aa Y x :: right).map (advanceN S))).map (advanceN S') =
        (crossed bb Z (n + 1) e :: ((A ++ [x]).map (moved aa Y) ++ right)).map (advanceN (S' + S)) := by
      rw [map_advanceN_plus, com, ← crossed_advanceN]
      show _ = (List.map (advanceN S) (crossed bb Z n (moved bb Z e) :: _)).map (advanceN S')
      simp
    rw [result] at rest
    rw [shape] at first
    obtain ⟨eL', eR', both, _⟩ := Span.seq first rest
    rw [← sh] at both
    exact ⟨S' + S, eL', eR', both⟩

namespace Take

open Ossify

def dist : Int := e.lo - a.hi

def m0 : Nat := lastBig dist a e (run.T + 1)

theorem dist_pos : 0 ≤ dist := by decide +kernel

theorem st0 : Start a e dist m0 :=
  { ck := by decide +kernel, ek := by decide +kernel, joined := joined_spec _ (by decide +kernel),
    clear := fun k hk => by
      have g : gapsB 4 (Free.period a e + 1) a e = true := by decide +kernel
      exact gaps_spec 4 _ a e g k (by omega),
    flies := fun k hk => by
      have g : gapsB 4 (m0 + 1) a e = true := by decide +kernel
      exact gaps_spec 4 _ a e g k (by omega),
    late := fun m hm => late_spec a e dist m0 (by decide +kernel) (by decide +kernel) m hm }

theorem short : m0 ≤ run.T := by decide +kernel

theorem len : run.edges.length = run.T + 1 := by decide +kernel

theorem up0 : Up a e 5 := up_of _ _ _ (by decide +kernel)

theorem left_ok : leftB a run.edges = true := by decide +kernel

theorem room : (advanceN run.T a).lo ≤ c'.lo + 150 := by decide +kernel

theorem c_kind : c'.kind = .C2 := by decide +kernel

theorem over : OverAt e c' true 0 := overAt_of _ _ _ _ (by decide +kernel)

end Take

end A4s

open Passes A4s in
theorem ebar_crosses_A4s (as : List PlacedGlider) (e : PlacedGlider) (s : Spaced4 as) (ke : e.kind = .Ebar)
    (j : Free.Joined (as ++ [e])) (ap : Free.Apart 0 (as ++ [e]))
    (near : ∀ x, as.getLast? = some x → Up x e 0 ∧ x.hi + A4s.Cross.dist ≤ e.lo) :
    ∃ S eL eR, Span S eL eR (as ++ [e])
      ((crossed A4s.Cross.bb A4s.Cross.Z as.length e :: as.map (moved A4s.Cross.aa A4s.Cross.Y)).map (advanceN S)) := by
  obtain ⟨S, eL, eR, h⟩ := A4s.passing as.length as e [] rfl s trivial ke j trivial near
    (fun _ h => by cases h) (fun _ _ _ h => by cases h) ap
  rw [List.append_nil] at h
  exact ⟨S, eL, eR, h⟩

open Passes A4s A4s.Take Ossify Free Check in
theorem ebar_ossified (as : List PlacedGlider) (x e : PlacedGlider) (sL : Spaced4 (as ++ [x])) (ke : e.kind = .Ebar)
    (J : Free.Joined (as ++ [x, e])) (up : Up x e 5) (near : x.hi + A4s.Take.dist ≤ e.lo) :
    ∃ S eL eR, ∃ c : PlacedGlider, c.kind = .C2 ∧ Span S eL eR (as ++ [x, e]) (as.map (advanceN S) ++ [c]) ∧
      OverAt e c true 0 ∧ ∀ z, (as.map (advanceN S)).getLast? = some z → z.hi + 13 ≤ c.lo := by
  obtain ⟨sA, kx, lastA⟩ := prefix4 as x sL
  obtain ⟨u, hu, hu5⟩ := up
  obtain ⟨u0, hu0, hu05⟩ := A4s.Take.up0
  have order : x.hi ≤ e.lo := by
    have := A4s.Take.dist_pos
    omega
  have Jxe : Free.Joined [x, e] := joined_suffix _ as J
  obtain ⟨n, m, X, h0, short0, ex, ey, wide⟩ :=
    enter A4s.Take.st0 x e kx ke Jxe u u0 hu hu0 (by omega) near order
  have hm : m ≤ run.T := Nat.le_trans short0 A4s.Take.short
  have kxn : (advanceN n x).kind = .A4 := (advanceN_spec n x).1.trans kx
  have An : Spaced4 (as.map (advanceN n)) := spaced4_advance n as sA
  have shape : as.map (advanceN n) ++ [advanceN n x, advanceN n e] ++ [] = (as ++ [x, e]).map (advanceN n) := by simp
  have pairAt : ∀ k, k ≤ n → (advanceN k x).hi ≤ (advanceN k e).lo ∧
      (n ≠ 0 → (advanceN k x).hi + 4 ≤ (advanceN k e).lo) := by
    intro k hk
    by_cases nz : n = 0
    · have k0 : k = 0 := by omega
      subst k0
      exact ⟨order, fun q => absurd nz q⟩
    · have := wide nz k hk
      exact ⟨by omega, fun _ => this⟩
  have order_k : ∀ k, k ≤ n → Free.Apart 0 ((as ++ [x, e]).map (advanceN k)) := by
    intro k hk
    rw [List.map_append, List.map_cons, List.map_cons, List.map_nil]
    have lastk : ((as ++ [x]).map (advanceN k)) = as.map (advanceN k) ++ [advanceN k x] := by simp
    exact apart4 _ _ [] (pairAt k hk).1 trivial _
      (by rw [← lastk]; exact Check.apart_mono (by omega) _ (spaced4_apart k _ sL))
  have rep : FliesFor m [Ossify.a, Ossify.e] := by
    intro k hk
    exact Free.flight k Ossify.a [Ossify.e] A4s.Take.st0.joined (fun q hq => ⟨by
      have := A4s.Take.st0.flies q (by omega)
      unfold Free.gap at this
      omega, trivial⟩)
  have Jn : Free.Joined [advanceN n x, advanceN n e] := joined_advance n [x, e] Jxe
  obtain ⟨eL', eR', M, E⟩ := transport0 Ossify.meets [advanceN n x, advanceN n e] m X Jn
    ⟨by have := (pairAt n (Nat.le_refl _)).1; omega, trivial⟩ rep hm (by rw [ex, ey]; rfl)
  have outs : [c'].map (Meeting.slide X) = [Meeting.slide X c'] := rfl
  rw [outs] at M
  have nearLeft : ∀ t, t ≤ run.T - m → ∀ z, (as.map (advanceN n)).getLast? = some z →
      (advanceN t z).hi + 13 ≤ eL' t := by
    intro t ht c2n hc2n
    rw [List.getLast?_map, Option.map_eq_some_iff] at hc2n
    obtain ⟨c2, hc2, rfl⟩ := hc2n
    obtain ⟨k2, a2⟩ := lastA c2 hc2
    have x1 := apart_adv c2 x k2 kx n 0 a2
    rw [moved_zero, moved_zero] at x1
    have x2 := apart_adv _ _ ((advanceN_spec n c2).1.trans k2) kxn t 0 x1
    rw [moved_zero, moved_zero] at x2
    have r := apart_room _ _ ((advanceN_spec t _).1.trans ((advanceN_spec n c2).1.trans k2))
      ((advanceN_spec t _).1.trans kxn) x2
    have eq : (advanceN t (advanceN n x)).lo = (advanceN (m + t) Ossify.a).lo + X := by
      rw [ex, advanceN_slide, ← advanceN_plus, slide_lo, Nat.add_comm t m]
    have l := leftB_spec Ossify.a run A4s.Take.left_ok A4s.Take.len (m + t) (by omega)
    have lh := lo_hi (advanceN (m + t) Ossify.a)
    rw [(E t ht).1]
    omega
  have nearRight : ∀ t, t ≤ run.T - m → ∀ z : PlacedGlider, ([] : List PlacedGlider).head? = some z →
      eR' t + 13 ≤ (advanceN t z).lo := fun _ _ _ h => by cases h
  have crossingQuiet : ∀ t, t ≤ run.T - m → Quiet.Quiet (evolve t (rowOf (as.map (advanceN n) ++
      [advanceN n x, advanceN n e] ++ []))) :=
    sides M.span _ _ (by rw [shape]; exact joined_advance n _ J) (by rw [shape]; exact order_k n (Nat.le_refl _))
      An trivial nearLeft nearRight
  have quietRow : ∀ k, k ≤ n → Quiet.Quiet (rowOf ((as ++ [x, e]).map (advanceN k))) := by
    intro k hk
    by_cases nz : n = 0
    · have kn : k = n := by omega
      rw [kn, ← shape]
      exact crossingQuiet 0 (Nat.zero_le _)
    have w := (pairAt k hk).2 nz
    have s : (as ++ [x, e]).map (advanceN k) = as.map (advanceN k) ++ advanceN k x :: advanceN k e :: [] := by simp
    have jk := joined_advance k _ J
    have ok := order_k k hk
    rw [s] at jk ok ⊢
    have lastk : ((as ++ [x]).map (advanceN k)) = as.map (advanceN k) ++ [advanceN k x] := by simp
    exact flight4_quiet _ _ ((advanceN_spec k x).1.trans kx) ((advanceN_spec k e).1.trans ke) []
      (fun _ h => by cases h) (fun _ h => by cases h) trivial w _
      (kinds4 _ (spaced4_advance k as sA)) (by rw [← lastk]; exact spaced4_apart k _ sL) jk ok
  have flown : FliesFor n (as ++ [x, e]) := by
    intro k hk
    by_cases nz : n = 0
    · have k0 : k = 0 := by omega
      subst k0
      have id0 : (as ++ [x, e]).map (advanceN 0) = as ++ [x, e] := List.map_id' _
      rw [id0]
      rfl
    have all4 : ∀ q, q ≤ k → Free.Apart 4 ((as ++ [x, e]).map (advanceN q)) := by
      intro q hq
      rw [List.map_append, List.map_cons, List.map_cons, List.map_nil]
      have lastq : ((as ++ [x]).map (advanceN q)) = as.map (advanceN q) ++ [advanceN q x] := by simp
      exact apart_glue4 _ _ [] ((pairAt q (by omega)).2 nz) trivial _
        (by rw [← lastq]; exact Check.apart_mono (by omega) _ (spaced4_apart q _ sL))
    cases hA : as ++ [x, e] with
    | nil => simp at hA
    | cons g l =>
      rw [hA] at all4 J
      exact Free.flight k g l J all4
  obtain ⟨eLf, eRf, pre⟩ := flight_span (as ++ [x, e]) (by simp) J n flown order_k quietRow
  obtain ⟨eLm, eRm, F⟩ := frame_span M.span (as.map (advanceN n)) []
    (by rw [shape]; exact joined_advance n _ J) (by rw [shape]; exact order_k n (Nat.le_refl _))
    (spaced4_flies _ An) trivial trivial
    (fun t _ => Check.apart_mono (by omega) _ (spaced4_apart t _ An)) (fun _ _ => trivial)
    (fun t ht z hz => by have := nearLeft t ht z hz; omega) (fun _ _ _ h => by cases h) crossingQuiet
  have mm : (as.map (advanceN n)).map (advanceN (run.T - m)) = as.map (advanceN (run.T - m + n)) :=
    (map_advanceN_plus _ _ as).symm
  simp only [List.map_nil, List.append_nil] at F shape
  rw [shape, mm] at F
  obtain ⟨eL'', eR'', whole, _⟩ := Span.seq pre F
  refine ⟨run.T - m + n, eL'', eR'', Meeting.slide X c', A4s.Take.c_kind, whole, ?_, fun z hz => ?_⟩
  · have ke0 : Ossify.e.kind = .Ebar := A4s.Take.st0.ek
    have cc : (Meeting.slide X c').kind = .C2 := A4s.Take.c_kind
    have cols := (overAt_iff _ _ _ _ (cols_Ebar _ ke0) (cols_C2 _ A4s.Take.c_kind) true 0).mp A4s.Take.over
    rw [overAt_iff _ _ _ _ (cols_Ebar _ ke) (cols_C2 _ cc)]
    have p1 := advanceN_spec n e
    have p2 := advanceN_spec m Ossify.e
    rw [ke, ebarT.2] at p1
    rw [ke0, ebarT.2] at p2
    have d := congrArg PlacedGlider.d ey
    have sd : ∀ g : PlacedGlider, (Meeting.slide X g).d = g.d + X := fun _ => rfl
    rw [sd, p1.2.2, p2.2.2] at d
    rw [sd]
    unfold overOf at cols ⊢
    omega
  · rw [List.getLast?_map, Option.map_eq_some_iff] at hz
    obtain ⟨c2, hc2, rfl⟩ := hz
    obtain ⟨k2, a2⟩ := lastA c2 hc2
    have x1 := apart_adv c2 x k2 kx n 0 a2
    rw [moved_zero, moved_zero] at x1
    have x2 := apart_adv _ _ ((advanceN_spec n c2).1.trans k2) kxn (run.T - m) 0 x1
    rw [moved_zero, moved_zero] at x2
    have r := apart_room _ _ ((advanceN_spec (run.T - m) _).1.trans ((advanceN_spec n c2).1.trans k2))
      ((advanceN_spec (run.T - m) _).1.trans kxn) x2
    have eq : (advanceN (run.T - m) (advanceN n x)).lo = (advanceN run.T Ossify.a).lo + X := by
      rw [ex, advanceN_slide, ← advanceN_plus, slide_lo, show run.T - m + m = run.T by omega]
    have rm := A4s.Take.room
    rw [advanceN_plus, slide_lo]
    omega

end Rule110
