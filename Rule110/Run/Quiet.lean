import Rule110.Fast.CollisionCheck
import Rule110.Run.Frame

namespace Rule110

namespace Quiet

open Free

def Quiet (x : Row) : Prop := ∀ j, spatial x j spatialF.length ≠ spatialF

theorem spatial_congr (x y : Row) (j : Int) (h : ∀ k : Nat, k < 14 → x (j + k) = y (j + k)) :
    spatial x j spatialF.length = spatial y j spatialF.length := by
  have len : spatialF.length = 14 := by decide
  rw [len]
  unfold spatial
  apply List.map_congr_left
  intro k hk
  exact h k (List.mem_range.mp hk)

theorem quiet_glue (x X Y : Row) (p q : Int) (h : p + 13 ≤ q) (hX : ∀ i, i < q → x i = X i)
    (hY : ∀ i, p ≤ i → x i = Y i) (qX : Quiet X) (qY : Quiet Y) : Quiet x := by
  intro j
  by_cases c : j + 14 ≤ q
  · rw [spatial_congr x X j (fun k hk => hX _ (by omega))]
    exact qX j
  · rw [spatial_congr x Y j (fun k hk => hY _ (by omega))]
    exact qY j

theorem quiet_shift (x : Row) (X : Int) (h : Quiet x) : Quiet (shiftRow x X) := by
  intro j
  have e : spatial (shiftRow x X) j spatialF.length = spatial x (j - X) spatialF.length := by
    unfold spatial
    apply List.map_congr_left
    intro k _
    show x (j + (k : Int) - X) = x (j - X + (k : Int))
    congr 1
    omega
  rw [e]
  exact h _

theorem quiet_slide (X : Int) (l : List PlacedGlider) (ne : l ≠ []) (h : Quiet (rowOf l)) :
    Quiet (rowOf (l.map (Meeting.slide X))) := by
  rw [rowOf_slide X ne]
  exact quiet_shift _ _ h

def quietB (gs : List PlacedGlider) (a z : PlacedGlider) : Bool :=
  let n := (z.hi - a.lo).toNat
  let w := placeBits (leftEther gs) (gs.map Crossing.piece) (a.lo - 13) (n + 27)
  bitsAgree (Check.matchF (n + 27) w) 0 0 (n + 13)

theorem quietB_spec (a z : PlacedGlider) (l : List PlacedGlider) (hz : (a :: l).getLast? = some z)
    (ho : Free.Apart 0 (a :: l)) (hj : Free.Joined (a :: l)) (h : quietB (a :: l) a z = true) :
    Quiet (rowOf (a :: l)) := by
  intro j
  by_cases c : j + 14 ≤ a.lo
  · exact Check.ether_quiet_at _ j a.leftPhase (fun k hk => Free.head_row _ _ _ _ (by omega))
  by_cases c2 : z.hi ≤ j
  · exact Check.ether_quiet_at _ j (rightEther (a :: l))
      (fun k _ => rowOf_ether l a z hz ho hj _ (by omega))
  intro hs
  unfold quietB at h
  dsimp only at h
  generalize hn : (z.hi - a.lo).toNat = n at h
  have row : placeBits (leftEther (a :: l)) ((a :: l).map Crossing.piece) (a.lo - 13) (n + 27) =
      bitsOf (rowOf (a :: l)) (a.lo - 13) (n + 27) := by
    rw [Check.rowOf_eq (a :: l) (List.cons_ne_nil _ _), bitsOf_placeRow]
  rw [row] at h
  have len : spatialF.length = 14 := by decide
  have bad : (Check.matchF (n + 27) (bitsOf (rowOf (a :: l)) (a.lo - 13) (n + 27))).testBit
      (j - (a.lo - 13)).toNat = true := by
    apply Check.matchF_testBit _ _ _ (by omega)
    intro p hp
    obtain ⟨-, lt, ep⟩ := List.mem_zipIdx hp
    simp only [Nat.zero_add, Nat.sub_zero] at lt ep
    rw [bitsOf_testBit, decide_eq_true (show (j - (a.lo - 13)).toNat + p.2 < n + 27 by omega), Bool.true_and,
      show a.lo - 13 + (((j - (a.lo - 13)).toNat + p.2 : Nat) : Int) = j + (p.2 : Int) by omega, ep]
    have := congrArg (fun l => l[p.2]?) hs
    simp only [spatial, List.getElem?_map, List.getElem?_range lt] at this
    rw [List.getElem?_eq_getElem lt] at this
    exact Option.some.inj this
  have z0 := bitsAgree_testBit h (j - (a.lo - 13)).toNat (Nat.zero_le _) (by omega)
  rw [bad, Nat.zero_testBit] at z0
  exact Bool.noConfusion z0

def base (k : GliderKind) (s : Fin k.returns.T) : PlacedGlider := ⟨k, s.val, s.isLt, 0⟩

theorem eq_base (p : PlacedGlider) (k : GliderKind) (h : p.kind = k) :
    ∃ s : Fin k.returns.T, p = Meeting.slide p.d (base k s) := by
  subst h
  exact ⟨⟨p.t, p.ht⟩, Meeting.glider_ext _ _ rfl rfl (show p.d = 0 + p.d by omega)⟩

def Ours (p : PlacedGlider) : Prop := p.kind = .C2 ∨ p.kind = .Ebar

def oneB (p : PlacedGlider) : Bool := quietB [p] p p

theorem c2_one : ∀ s : Fin GliderKind.C2.returns.T, oneB (base .C2 s) = true := by decide +kernel

theorem ebar_one : ∀ s : Fin GliderKind.Ebar.returns.T, oneB (base .Ebar s) = true := by decide +kernel

theorem one_quiet (p : PlacedGlider) (h : Ours p) : Quiet (rowOf [p]) := by
  have go : ∀ k, p.kind = k → (∀ s : Fin k.returns.T, oneB (base k s) = true) → Quiet (rowOf [p]) := by
    intro k hk f
    obtain ⟨s, e⟩ := eq_base p k hk
    have q := quietB_spec (base k s) (base k s) [] rfl trivial trivial (f s)
    have m := quiet_slide p.d [base k s] (List.cons_ne_nil _ _) q
    rw [List.map_cons, List.map_nil, ← e] at m
    exact m
  rcases h with h | h
  · exact go _ h c2_one
  · exact go _ h ebar_one

def nearB (a b : PlacedGlider) (g : Nat) : Bool :=
  let b' := Meeting.slide (a.hi + 4 + g - b.lo) b
  (a.rightPhase - b'.leftPhase) % 14 != 0 || quietB [a, b'] a b'

theorem c2_ebar : ∀ s : Fin GliderKind.C2.returns.T, ∀ t : Fin GliderKind.Ebar.returns.T, ∀ g : Fin 9,
    nearB (base .C2 s) (base .Ebar t) g.val = true := by decide +kernel

theorem ebar_c2 : ∀ s : Fin GliderKind.Ebar.returns.T, ∀ t : Fin GliderKind.C2.returns.T, ∀ g : Fin 9,
    nearB (base .Ebar s) (base .C2 t) g.val = true := by decide +kernel

theorem near_quiet (a b : PlacedGlider) (ka kb : GliderKind) (ha : a.kind = ka) (hb : b.kind = kb)
    (f : ∀ s : Fin ka.returns.T, ∀ t : Fin kb.returns.T, ∀ g : Fin 9, nearB (base ka s) (base kb t) g.val = true)
    (j : Free.Joined [a, b]) (o : a.hi + 4 ≤ b.lo) (small : b.lo < a.hi + 13) : Quiet (rowOf [a, b]) := by
  obtain ⟨s, ea⟩ := eq_base a ka ha
  obtain ⟨t, eb⟩ := eq_base b kb hb
  have F := f s t ⟨(b.lo - a.hi - 4).toNat, by omega⟩
  have al : (Meeting.slide a.d (base ka s)).hi = (base ka s).hi + a.d := moveBy_hi _ _
  have bl : (Meeting.slide b.d (base kb t)).lo = (base kb t).lo + b.d := moveBy_lo _ _
  rw [← ea] at al
  rw [← eb] at bl
  unfold nearB at F
  dsimp only at F
  generalize hb' : Meeting.slide ((base ka s).hi + 4 + ((b.lo - a.hi - 4).toNat : Int) - (base kb t).lo)
    (base kb t) = b' at F
  have back : Meeting.slide a.d b' = b := by
    rw [← hb']
    refine Meeting.glider_ext _ _ ?_ ?_ ?_
    · exact hb.symm
    · exact (congrArg PlacedGlider.t eb).symm
    · show 0 + ((base ka s).hi + 4 + ((b.lo - a.hi - 4).toNat : Int) - (base kb t).lo) + a.d = b.d
      omega
  have lst : [base ka s, b'].map (Meeting.slide a.d) = [a, b] := by
    rw [List.map_cons, List.map_cons, List.map_nil, ← ea, back]
  have jj : Free.Joined [base ka s, b'] := by
    refine ⟨?_, trivial⟩
    have h1 := (show Free.Joined ([a, b].map (Meeting.slide (-a.d))) from joined_slide _ _ j).1
    have e1 : Meeting.slide (-a.d) a = base ka s := by
      refine Meeting.glider_ext _ _ ha (by have := congrArg PlacedGlider.t ea; exact this) ?_
      show a.d + -a.d = 0
      omega
    have e2 : Meeting.slide (-a.d) b = b' := by
      rw [← back]
      refine Meeting.glider_ext _ _ rfl rfl ?_
      show b'.d + a.d + -a.d = b'.d
      omega
    rwa [e1, e2] at h1
  have ap : Free.Apart 0 [base ka s, b'] := by
    refine ⟨?_, trivial⟩
    have l : b'.lo = (base kb t).lo + ((base ka s).hi + 4 + ((b.lo - a.hi - 4).toNat : Int) - (base kb t).lo) := by
      rw [← hb']
      exact moveBy_lo _ _
    omega
  have q : quietB [base ka s, b'] (base ka s) b' = true := by
    rcases Bool.or_eq_true_iff.mp F with F | F
    · rw [bne_iff_ne] at F
      exact absurd jj.1 F
    · exact F
  have m := quiet_slide a.d [base ka s, b'] (List.cons_ne_nil _ _)
    (quietB_spec (base ka s) b' [b'] rfl ap jj q)
  rwa [lst] at m

theorem pair_quiet (a b : PlacedGlider) (mixed : a.kind = .C2 ∧ b.kind = .Ebar ∨ a.kind = .Ebar ∧ b.kind = .C2)
    (j : Free.Joined [a, b]) (o : a.hi + 4 ≤ b.lo) : Quiet (rowOf [a, b]) := by
  by_cases far : a.hi + 13 ≤ b.lo
  · have ap : Free.Apart 0 [a, b] := ⟨by omega, trivial⟩
    have ha : Ours a := mixed.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hb : Ours b := mixed.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    refine quiet_glue _ (rowOf [a]) (rowOf [b]) a.hi b.lo far (fun i hi => ?_) (fun i hi => ?_)
      (one_quiet a ha) (one_quiet b hb)
    · exact rowOf_before a [] b [] i hi
    · exact row_after b [] i [] a a rfl ap j hi
  · have small : b.lo < a.hi + 13 := by omega
    rcases mixed with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact near_quiet a b _ _ ha hb c2_ebar j o small
    · exact near_quiet a b _ _ ha hb ebar_c2 j o small

def triB (a e c : PlacedGlider) (g : Nat) : Bool :=
  let e' := Meeting.slide (a.hi + 4 + g - e.lo) e
  (a.rightPhase - e'.leftPhase) % 14 != 0 ||
    (List.range 5).all fun h =>
      let c' := Meeting.slide (e'.hi + 4 + h - c.lo) c
      (e'.rightPhase - c'.leftPhase) % 14 != 0 || decide (a.hi + 13 ≤ c'.lo) || quietB [a, e', c'] a c'

def triAll (s : Fin GliderKind.C2.returns.T) : Bool :=
  (List.finRange GliderKind.Ebar.returns.T).all fun t => (List.finRange GliderKind.C2.returns.T).all fun u =>
    (List.range 5).all fun g => triB (base .C2 s) (base .Ebar t) (base .C2 u) g

theorem c2_ebar_c2 : ∀ s : Fin GliderKind.C2.returns.T, triAll s = true := by decide +kernel

theorem tri_quiet (a e c : PlacedGlider) (ha : a.kind = .C2) (he : e.kind = .Ebar) (hc : c.kind = .C2)
    (j : Free.Joined [a, e, c]) (o : a.hi + 4 ≤ e.lo) (o' : e.hi + 4 ≤ c.lo) (small : c.lo < a.hi + 13) :
    Quiet (rowOf [a, e, c]) := by
  obtain ⟨s, ea⟩ := eq_base a _ ha
  obtain ⟨t, ee⟩ := eq_base e _ he
  obtain ⟨u, ec⟩ := eq_base c _ hc
  have le := lo_hi e
  have F := c2_ebar_c2 s
  unfold triAll at F
  have F1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp F t (List.mem_finRange t)) u
    (List.mem_finRange u)) (e.lo - a.hi - 4).toNat (List.mem_range.mpr (by omega))
  have al : (Meeting.slide a.d (base .C2 s)).hi = (base .C2 s).hi + a.d := moveBy_hi _ _
  have el : (Meeting.slide e.d (base .Ebar t)).lo = (base .Ebar t).lo + e.d := moveBy_lo _ _
  have eh : (Meeting.slide e.d (base .Ebar t)).hi = (base .Ebar t).hi + e.d := moveBy_hi _ _
  have cl : (Meeting.slide c.d (base .C2 u)).lo = (base .C2 u).lo + c.d := moveBy_lo _ _
  rw [← ea] at al
  rw [← ee] at el eh
  rw [← ec] at cl
  unfold triB at F1
  dsimp only at F1
  generalize he' : Meeting.slide ((base .C2 s).hi + 4 + ((e.lo - a.hi - 4).toNat : Int) - (base .Ebar t).lo)
    (base .Ebar t) = e' at F1
  have eback : Meeting.slide a.d e' = e := by
    rw [← he']
    refine Meeting.glider_ext _ _ he.symm (show (base .Ebar t).t = e.t from (congrArg PlacedGlider.t ee).symm) ?_
    show 0 + ((base .C2 s).hi + 4 + ((e.lo - a.hi - 4).toNat : Int) - (base .Ebar t).lo) + a.d = e.d
    omega
  have elo : e'.lo + a.d = e.lo := by
    have x : (Meeting.slide a.d e').lo = e'.lo + a.d := moveBy_lo _ _
    rw [eback] at x
    omega
  have ehi : e'.hi + a.d = e.hi := by
    have x : (Meeting.slide a.d e').hi = e'.hi + a.d := moveBy_hi _ _
    rw [eback] at x
    omega
  have jj0 : Free.Joined ([a, e, c].map (Meeting.slide (-a.d))) := joined_slide _ _ j
  have m1 : Meeting.slide (-a.d) a = base .C2 s := by
    refine Meeting.glider_ext _ _ ha (by have := congrArg PlacedGlider.t ea; exact this) ?_
    show a.d + -a.d = 0
    omega
  have m2 : Meeting.slide (-a.d) e = e' := by
    rw [← eback]
    refine Meeting.glider_ext _ _ rfl rfl ?_
    show e'.d + a.d + -a.d = e'.d
    omega
  have F2 := List.all_eq_true.mp (show (List.range 5).all _ = true from by
    rcases Bool.or_eq_true_iff.mp F1 with F1 | F1
    · rw [bne_iff_ne] at F1
      rw [List.map_cons, List.map_cons, m1, m2] at jj0
      exact absurd jj0.1 F1
    · exact F1) (c.lo - e.hi - 4).toNat (List.mem_range.mpr (by omega))
  generalize hc' : Meeting.slide (e'.hi + 4 + ((c.lo - e.hi - 4).toNat : Int) - (base .C2 u).lo)
    (base .C2 u) = c' at F2
  have cback : Meeting.slide a.d c' = c := by
    rw [← hc']
    refine Meeting.glider_ext _ _ hc.symm (show (base .C2 u).t = c.t from (congrArg PlacedGlider.t ec).symm) ?_
    show 0 + (e'.hi + 4 + ((c.lo - e.hi - 4).toNat : Int) - (base .C2 u).lo) + a.d = c.d
    omega
  have clo : c'.lo + a.d = c.lo := by
    have x : (Meeting.slide a.d c').lo = c'.lo + a.d := moveBy_lo _ _
    rw [cback] at x
    omega
  have m3 : Meeting.slide (-a.d) c = c' := by
    rw [← cback]
    refine Meeting.glider_ext _ _ rfl rfl ?_
    show c'.d + a.d + -a.d = c'.d
    omega
  have lst : [base .C2 s, e', c'].map (Meeting.slide a.d) = [a, e, c] := by
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, ← ea, eback, cback]
  have jj : Free.Joined [base .C2 s, e', c'] := by
    rwa [List.map_cons, List.map_cons, List.map_cons, List.map_nil, m1, m2, m3] at jj0
  have ap : Free.Apart 0 [base .C2 s, e', c'] := ⟨by omega, by omega, trivial⟩
  have q : quietB [base .C2 s, e', c'] (base .C2 s) c' = true := by
    rcases Bool.or_eq_true_iff.mp F2 with F2 | F2
    · rcases Bool.or_eq_true_iff.mp F2 with F2 | F2
      · rw [bne_iff_ne] at F2
        exact absurd jj.2.1 F2
      · have := of_decide_eq_true F2
        omega
    · exact F2
  have m := quiet_slide a.d [base .C2 s, e', c'] (List.cons_ne_nil _ _)
    (quietB_spec (base .C2 s) c' [e', c'] rfl ap jj q)
  rwa [lst] at m

theorem c2_quiet : ∀ l : List PlacedGlider, (∀ g, g ∈ l → g.kind = .C2) → Free.Joined l → Free.Apart 13 l →
    Quiet (rowOf l)
  | [], _, _, _ => fun j => Check.ether_quiet_at _ j 0 (fun _ _ => rfl)
  | [a], k, _, _ => one_quiet a (Or.inl (k a List.mem_cons_self))
  | a :: b :: r, k, j, o => by
    have h1 : a.hi + 13 ≤ b.lo := o.1
    have ap : Free.Apart 0 (a :: b :: r) := Check.apart_mono (by omega) _ o
    refine quiet_glue _ (rowOf [a]) (rowOf (b :: r)) a.hi b.lo h1 (fun i hi => ?_) (fun i hi => ?_)
      (one_quiet a (Or.inl (k a List.mem_cons_self)))
      (c2_quiet (b :: r) (fun g hg => k g (List.mem_cons_of_mem _ hg)) j.2 o.2)
    · exact rowOf_before a [] b r i hi
    · exact row_after b r i [] a a rfl ap j hi

theorem after_ebar (e : PlacedGlider) (ke : e.kind = .Ebar) (right : List PlacedGlider)
    (kr : ∀ g, g ∈ right → g.kind = .C2) (j : Free.Joined (e :: right)) (o : Free.Apart 4 (e :: right))
    (far : Free.Apart 13 right) : Quiet (rowOf (e :: right)) := by
  cases right with
  | nil => exact one_quiet e (Or.inr ke)
  | cons b r =>
    have kb : b.kind = .C2 := kr b List.mem_cons_self
    have h1 : e.hi + 4 ≤ b.lo := o.1
    have P : Quiet (rowOf [e, b]) := pair_quiet e b (Or.inr ⟨ke, kb⟩) ⟨j.1, trivial⟩ h1
    cases r with
    | nil => exact P
    | cons b2 r2 =>
      have h2 : b.hi + 13 ≤ b2.lo := far.1
      have le := lo_hi b
      have ap : Free.Apart 0 (e :: b :: b2 :: r2) := Check.apart_mono (by omega) _ o
      refine quiet_glue _ (rowOf [e, b]) (rowOf (b :: b2 :: r2)) e.hi b2.lo (by omega) (fun i hi => ?_)
        (fun i hi => ?_) P (c2_quiet _ kr j.2 far)
      · exact rowOf_before e [b] b2 r2 i hi
      · exact row_after b (b2 :: r2) i [] e e rfl ap j hi

theorem ebar_quiet (e : PlacedGlider) (ke : e.kind = .Ebar) (right : List PlacedGlider)
    (kr : ∀ g, g ∈ right → g.kind = .C2) (far : Free.Apart 13 right) :
    ∀ A : List PlacedGlider, (∀ g, g ∈ A → g.kind = .C2) → Free.Apart 13 A → Free.Joined (A ++ e :: right) →
      Free.Apart 4 (A ++ e :: right) → Quiet (rowOf (A ++ e :: right))
  | [], _, _, j, o => after_ebar e ke right kr j o far
  | [a], k, _, j, o => by
    have ka : a.kind = .C2 := k a List.mem_cons_self
    have h1 : a.hi + 4 ≤ e.lo := o.1
    have le := lo_hi e
    have ap : Free.Apart 0 (a :: e :: right) := Check.apart_mono (by omega) _ o
    have P : Quiet (rowOf [a, e]) := pair_quiet a e (Or.inl ⟨ka, ke⟩) ⟨j.1, trivial⟩ h1
    have E : Quiet (rowOf (e :: right)) := after_ebar e ke right kr j.2 o.2 far
    cases right with
    | nil => exact P
    | cons b r =>
      have h2 : e.hi + 4 ≤ b.lo := o.2.1
      by_cases c : a.hi + 13 ≤ b.lo
      · refine quiet_glue _ (rowOf [a, e]) (rowOf (e :: b :: r)) a.hi b.lo c (fun i hi => ?_) (fun i hi => ?_) P E
        · exact rowOf_before a [e] b r i hi
        · exact row_after e (b :: r) i [] a a rfl ap j hi
      · have T : Quiet (rowOf [a, e, b]) :=
          tri_quiet a e b ka ke (kr b List.mem_cons_self) ⟨j.1, j.2.1, trivial⟩ h1 h2 (by omega)
        cases r with
        | nil => exact T
        | cons b2 r2 =>
          have h3 : b.hi + 13 ≤ b2.lo := far.1
          have lb := lo_hi b
          refine quiet_glue _ (rowOf [a, e, b]) (rowOf (b :: b2 :: r2)) e.hi b2.lo (by omega) (fun i hi => ?_)
            (fun i hi => ?_) T (c2_quiet _ kr j.2.2 far)
          · exact rowOf_before a [e, b] b2 r2 i hi
          · exact row_after b (b2 :: r2) i [e] a e rfl ap j hi
  | a :: a' :: A, k, farA, j, o => by
    have h1 : a.hi + 13 ≤ a'.lo := farA.1
    have ap : Free.Apart 0 (a :: a' :: (A ++ e :: right)) := Check.apart_mono (by omega) _ o
    refine quiet_glue _ (rowOf [a]) (rowOf (a' :: A ++ e :: right)) a.hi a'.lo h1 (fun i hi => ?_)
      (fun i hi => ?_) (one_quiet a (Or.inl (k a List.mem_cons_self)))
      (ebar_quiet e ke right kr far (a' :: A) (fun g hg => k g (List.mem_cons_of_mem _ hg)) farA.2 j.2 o.2)
    · exact rowOf_before a [] a' (A ++ e :: right) i hi
    · exact row_after a' (A ++ e :: right) i [] a a rfl ap j hi

theorem joined_left : ∀ l s : List PlacedGlider, Free.Joined (l ++ s) → Free.Joined l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: b :: l, s, h => ⟨h.1, joined_left (b :: l) s h.2⟩

theorem joined_right (s : List PlacedGlider) : ∀ l, Free.Joined (l ++ s) → Free.Joined s
  | [], h => h
  | [a], h => by
    cases s with
    | nil => trivial
    | cons b s => exact h.2
  | _ :: b :: l, h => joined_right s (b :: l) h.2

theorem apart_left (c : Int) : ∀ l s : List PlacedGlider, Free.Apart c (l ++ s) → Free.Apart c l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: b :: l, s, h => ⟨h.1, apart_left c (b :: l) s h.2⟩

theorem apart_right (c : Int) (s : List PlacedGlider) : ∀ l, Free.Apart c (l ++ s) → Free.Apart c s
  | [], h => h
  | [a], h => by
    cases s with
    | nil => trivial
    | cons b s => exact h.2
  | _ :: b :: l, h => apart_right c s (b :: l) h.2

theorem flies_one (z : PlacedGlider) : Free.Flies [z] := fun n => Free.flight_widening n z [] trivial trivial

theorem c2_row (A : List PlacedGlider) (k : ∀ g, g ∈ A → g.kind = .C2) (j : Free.Joined A) (t : Nat)
    (o : Free.Apart 13 (A.map (advanceN t))) : Quiet (rowOf (A.map (advanceN t))) := by
  refine c2_quiet _ (fun g hg => ?_) (joined_advance t _ j) o
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
  exact (advanceN_spec t p).1.trans (k p hp)

theorem left_quiet {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (h : Span T eL eR inp out)
    (A : List PlacedGlider) (k : ∀ g, g ∈ A → g.kind = .C2) (j : Free.Joined (A ++ inp))
    (o : Free.Apart 0 (A ++ inp)) (fl : Free.Flies A) (ap : ∀ t, t ≤ T → Free.Apart 13 (A.map (advanceN t)))
    (cl : ∀ t, t ≤ T → ∀ z, A.getLast? = some z → (advanceN t z).hi + 2 ≤ eL t)
    (three : ∀ z, A.getLast? = some z → ∀ t, t ≤ T → Quiet (evolve t (rowOf ([z] ++ inp)))) :
    ∀ t, t ≤ T → Quiet (evolve t (rowOf (A ++ inp))) := by
  intro t ht
  rcases List.eq_nil_or_concat A with nil | ⟨A1, z, split⟩
  · subst nil
    exact h.quiet t ht
  rw [List.concat_eq_append] at split
  have lz : A.getLast? = some z := by rw [split]; simp
  have T3 := three z lz t ht
  rcases List.eq_nil_or_concat A1 with nil | ⟨A2, y, split2⟩
  · rw [split, nil]
    exact T3
  rw [List.concat_eq_append] at split2
  have kz : z.kind = .C2 := k z (by rw [split]; simp)
  have jz : Free.Joined ([z] ++ inp) := by
    rw [split, List.append_assoc] at j
    exact joined_right _ _ j
  have oz : Free.Apart 0 ([z] ++ inp) := by
    rw [split, List.append_assoc] at o
    exact apart_right _ _ _ o
  have F := (frame h A [] (by rwa [List.append_nil]) (by rwa [List.append_nil]) fl trivial
    (fun s hs => Check.apart_mono (by omega) _ (ap s hs)) trivial cl (fun _ _ _ e => by cases e)).2.2.2
  have G := (frame h [z] [] (by rwa [List.append_nil]) (by rwa [List.append_nil]) (flies_one z) trivial
    (fun _ _ => trivial) trivial
    (fun s hs w e => by
      have : z = w := Option.some.inj e
      subst this
      exact cl s hs z lz) (fun _ _ _ e => by cases e)).2.2.2
  simp only [List.append_nil] at F G
  have shape : A.map (advanceN t) = (A2.map (advanceN t) ++ [advanceN t y]) ++ [advanceN t z] := by
    rw [split, split2]; simp
  have apt := ap t ht
  have yz : (advanceN t y).hi + 13 ≤ (advanceN t z).lo := by
    have q := apt
    rw [shape, List.append_assoc] at q
    exact (apart_right _ _ _ q).1
  have wz := lo_hi (advanceN t z)
  have cz := cl t ht z lz
  have hiz : ∀ i, eL t ≤ i → ∀ w, A.getLast? = some w → (advanceN t w).hi ≤ i := by
    intro i hi w e
    rw [lz] at e
    cases e
    omega
  refine quiet_glue _ (rowOf (A.map (advanceN t))) (evolve t (rowOf ([z] ++ inp))) (advanceN t y).hi (eL t)
    (by omega) (fun i hi => ?_) (fun i hi => ?_)
    (c2_row A k (joined_left _ _ j) t apt) T3
  · exact (F t ht i).1 z lz hi
  · by_cases c : i < eL t
    · rw [(F t ht i).1 z lz c, (G t ht i).1 z rfl c, shape]
      have J := joined_advance t _ (joined_left _ _ j)
      have O := Check.apart_mono (show (0 : Int) ≤ 13 by omega) _ apt
      rw [shape] at J O
      cases hA2 : A2.map (advanceN t) with
      | nil =>
        rw [hA2] at J O
        exact row_after (advanceN t z) [] i [] (advanceN t y) (advanceN t y) rfl O J hi
      | cons a r =>
        rw [hA2] at J O
        rw [List.append_assoc] at J O ⊢
        have e : a :: r ++ ([advanceN t y] ++ [advanceN t z]) = a :: (r ++ [advanceN t y]) ++ [advanceN t z] := by
          simp
        rw [List.cons_append] at e J O ⊢
        rw [e] at J O ⊢
        exact row_after (advanceN t z) [] i (r ++ [advanceN t y]) a (advanceN t y)
          (by rw [← List.cons_append, List.getLast?_concat]) O J hi
    · have big : eL t ≤ i := by omega
      rw [(F t ht i).2.1 (hiz i big) (fun _ e => by cases e),
        (G t ht i).2.1 (fun w e => by
          have : z = w := Option.some.inj e
          subst this
          omega) (fun _ e => by cases e)]

theorem right_quiet {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (h : Span T eL eR inp out)
    (B : List PlacedGlider) (k : ∀ g, g ∈ B → g.kind = .C2) (j : Free.Joined (inp ++ B))
    (o : Free.Apart 0 (inp ++ B)) (fl : Free.Flies B) (ap : ∀ t, t ≤ T → Free.Apart 13 (B.map (advanceN t)))
    (cl : ∀ t, t ≤ T → ∀ b, B.head? = some b → eR t + 2 ≤ (advanceN t b).lo)
    (three : ∀ b, B.head? = some b → ∀ t, t ≤ T → Quiet (evolve t (rowOf (inp ++ [b])))) :
    ∀ t, t ≤ T → Quiet (evolve t (rowOf (inp ++ B))) := by
  intro t ht
  cases B with
  | nil =>
    rw [List.append_nil]
    exact h.quiet t ht
  | cons b B1 =>
    have T3 := three b rfl t ht
    cases B1 with
    | nil => exact T3
    | cons b2 B2 =>
      have kb : b.kind = .C2 := k b (by simp)
      have jb : Free.Joined (inp ++ [b]) :=
        joined_left _ (b2 :: B2) (by rwa [List.append_assoc])
      have ob : Free.Apart 0 (inp ++ [b]) :=
        apart_left _ _ (b2 :: B2) (by rwa [List.append_assoc])
      have F := (frame h [] (b :: b2 :: B2) j o trivial fl (fun _ _ => trivial)
        (Check.apart_mono (by omega) _ (ap T (Nat.le_refl _))) (fun _ _ _ e => by cases e) cl).2.2.2
      have G := (frame h [] [b] jb ob trivial (flies_one b) (fun _ _ => trivial) trivial (fun _ _ _ e => by cases e)
        (fun s hs w e => by
          have : b = w := Option.some.inj e
          subst this
          exact cl s hs b rfl)).2.2.2
      simp only [List.nil_append] at F G
      have apt := ap t ht
      have wb := lo_hi (advanceN t b)
      have cb := cl t ht b rfl
      have bb : (advanceN t b).hi + 13 ≤ (advanceN t b2).lo := apt.1
      have near : ∀ i, i < eR t → ∀ w, (b :: b2 :: B2).head? = some w → i < (advanceN t w).lo := by
        intro i hi w e
        have : b = w := Option.some.inj e
        subst this
        omega
      refine quiet_glue _ (evolve t (rowOf (inp ++ [b]))) (rowOf ((b :: b2 :: B2).map (advanceN t))) (eR t)
        (advanceN t b2).lo (by omega) (fun i hi => ?_) (fun i hi => ?_) T3
        (c2_row _ k (joined_right _ _ j) t apt)
      · by_cases c : i < eR t
        · rw [(F t ht i).2.1 (fun _ e => by cases e) (near i c),
            (G t ht i).2.1 (fun _ e => by cases e) (fun w e => by
              have : b = w := Option.some.inj e
              subst this
              omega)]
        · rw [(F t ht i).2.2 b rfl (by omega), (G t ht i).2.2 b rfl (by omega)]
          exact rowOf_before (advanceN t b) [] (advanceN t b2) (B2.map (advanceN t)) i hi
      · exact (F t ht i).2.2 b rfl hi

theorem sides_quiet {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (h : Span T eL eR inp out)
    (A B : List PlacedGlider) (kA : ∀ g, g ∈ A → g.kind = .C2) (kB : ∀ g, g ∈ B → g.kind = .C2)
    (j : Free.Joined (A ++ inp ++ B)) (o : Free.Apart 0 (A ++ inp ++ B)) (flA : Free.Flies A) (flB : Free.Flies B)
    (apA : ∀ t, t ≤ T → Free.Apart 13 (A.map (advanceN t))) (apB : ∀ t, t ≤ T → Free.Apart 13 (B.map (advanceN t)))
    (cA : ∀ t, t ≤ T → ∀ z, A.getLast? = some z → (advanceN t z).hi + 2 ≤ eL t)
    (cB : ∀ t, t ≤ T → ∀ b, B.head? = some b → eR t + 2 ≤ (advanceN t b).lo)
    (wide : ∀ t, t ≤ T → eL t + 9 ≤ eR t)
    (threeA : ∀ z, A.getLast? = some z → ∀ t, t ≤ T → Quiet (evolve t (rowOf ([z] ++ inp))))
    (threeB : ∀ b, B.head? = some b → ∀ t, t ≤ T → Quiet (evolve t (rowOf (inp ++ [b])))) :
    ∀ t, t ≤ T → Quiet (evolve t (rowOf (A ++ inp ++ B))) := by
  intro t ht
  have jA : Free.Joined (A ++ inp) := joined_left _ _ j
  have oA : Free.Apart 0 (A ++ inp) := apart_left _ _ _ o
  have jB : Free.Joined (inp ++ B) := by
    rw [List.append_assoc] at j
    exact joined_right _ _ j
  have oB : Free.Apart 0 (inp ++ B) := by
    rw [List.append_assoc] at o
    exact apart_right _ _ _ o
  have L := left_quiet h A kA jA oA flA apA cA threeA t ht
  have R := right_quiet h B kB jB oB flB apB cB threeB t ht
  cases hz : A.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hz
    subst hz
    exact R
  | some z =>
    cases hb : B.head? with
    | none =>
      rw [List.head?_eq_none_iff] at hb
      subst hb
      rw [List.append_nil]
      exact L
    | some b =>
      have F := (frame h A B j o flA flB (fun s hs => Check.apart_mono (by omega) _ (apA s hs))
        (Check.apart_mono (by omega) _ (apB T (Nat.le_refl _))) cA cB).2.2.2
      have FA := (frame h A [] (by rwa [List.append_nil]) (by rwa [List.append_nil]) flA trivial
        (fun s hs => Check.apart_mono (by omega) _ (apA s hs)) trivial cA (fun _ _ _ e => by cases e)).2.2.2
      have FB := (frame h [] B jB oB trivial flB (fun _ _ => trivial)
        (Check.apart_mono (by omega) _ (apB T (Nat.le_refl _))) (fun _ _ _ e => by cases e) cB).2.2.2
      simp only [List.append_nil, List.nil_append] at FA FB
      have cz := cA t ht z hz
      have cb := cB t ht b hb
      have w := wide t ht
      have pastA : ∀ i, (advanceN t z).hi ≤ i → ∀ u, A.getLast? = some u → (advanceN t u).hi ≤ i := by
        intro i hi u e
        rw [hz] at e
        cases e
        exact hi
      have beforeB : ∀ i, i < (advanceN t b).lo → ∀ u, B.head? = some u → i < (advanceN t u).lo := by
        intro i hi u e
        rw [hb] at e
        cases e
        exact hi
      refine quiet_glue _ (evolve t (rowOf (A ++ inp))) (evolve t (rowOf (inp ++ B))) (advanceN t z).hi
        (advanceN t b).lo (by omega) (fun i hi => ?_) (fun i hi => ?_) L R
      · by_cases c : i < eL t
        · rw [(F t ht i).1 z hz c, (FA t ht i).1 z hz c]
        · have p : (advanceN t z).hi ≤ i := by omega
          rw [(F t ht i).2.1 (pastA i p) (beforeB i hi),
            (FA t ht i).2.1 (pastA i p) (fun _ e => by cases e)]
      · by_cases c : eR t ≤ i
        · rw [(F t ht i).2.2 b hb c, (FB t ht i).2.2 b hb c]
        · have q : i < (advanceN t b).lo := by omega
          rw [(F t ht i).2.1 (pastA i hi) (beforeB i q),
            (FB t ht i).2.1 (fun _ e => by cases e) (beforeB i q)]

end Quiet

end Rule110
