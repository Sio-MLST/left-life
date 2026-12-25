import Rule110.Ether.Class
import Rule110.Ether.Flight
import Rule110.Run.Meeting

namespace Rule110

namespace Meeting

open Free

theorem advanceN_inj (a : Nat) (p q : PlacedGlider) (h : advanceN a p = advanceN a q) : p = q := by
  obtain ⟨p1, p2, p3⟩ := advanceN_spec a p
  obtain ⟨q1, q2, q3⟩ := advanceN_spec a q
  have hk : p.kind = q.kind := by rw [← p1, ← q1, h]
  have ht : (p.t + a) % p.kind.returns.T = (q.t + a) % q.kind.returns.T := by rw [← p2, ← q2, h]
  have hd := p3.symm.trans ((congrArg PlacedGlider.d h).trans q3)
  have pt := p.ht
  have qt := q.ht
  rw [← hk] at ht hd qt
  have e : p.t = q.t := by
    have x : p.t % p.kind.returns.T = q.t % p.kind.returns.T := by
      have h1 : (((p.t + a) % p.kind.returns.T : Nat) : Int) = (((q.t + a) % p.kind.returns.T : Nat) : Int) := congrArg _ ht
      push_cast at h1
      have h3 : ((p.t : Int) + a - a) % (p.kind.returns.T : Int) = ((q.t : Int) + a - a) % (p.kind.returns.T : Int) := by
        rw [Int.sub_emod, h1, ← Int.sub_emod]
      rw [Int.add_sub_cancel, Int.add_sub_cancel] at h3
      exact_mod_cast h3
    rwa [Nat.mod_eq_of_lt pt, Nat.mod_eq_of_lt qt] at x
  rw [← e] at hd
  exact glider_ext _ _ hk e (by omega)

theorem advanceN_advanceN (a b : Nat) (p : PlacedGlider) : advanceN a (advanceN b p) = advanceN (b + a) p := by
  induction b generalizing p with
  | zero => rw [Nat.zero_add]; rfl
  | succ b ih =>
    rw [show b + 1 + a = (b + a) + 1 by omega]
    exact ih p.advance

theorem slide_eq_moveBy (X : Int) (p : PlacedGlider) : slide X p = moveBy X p := rfl

theorem advanceN_slide (n : Nat) (X : Int) (p : PlacedGlider) : advanceN n (slide X p) = slide X (advanceN n p) :=
  moveBy_advanceN X n p

theorem slide_slide (X Y : Int) (p : PlacedGlider) : slide X (slide Y p) = slide (Y + X) p := by
  refine glider_ext _ _ rfl rfl ?_
  show p.d + Y + X = p.d + (Y + X)
  omega

def Carries (x g : PlacedGlider) : Prop :=
  g.kind.returns.T ∣ x.kind.returns.T ∧
    (g.kind.returns.T : Int) * x.kind.returns.d = (x.kind.returns.T : Int) * g.kind.returns.d

theorem symmetry_carries (x g : PlacedGlider) (c : Carries x g) (n m : Nat) (s : Int)
    (h : advanceN n x = slide s (advanceN m x)) : advanceN n g = slide s (advanceN m g) := by
  obtain ⟨a1, a2, a3⟩ := advanceN_spec n x
  obtain ⟨b1, b2, b3⟩ := advanceN_spec m x
  have ht : (x.t + n) % x.kind.returns.T = (x.t + m) % x.kind.returns.T := by
    rw [← a2, ← b2, h]; rfl
  have hd : (advanceN n x).d = (advanceN m x).d + s := by rw [h]; rfl
  rw [a3, b3] at hd
  have hT := x.kind.returns.pos
  have en := Nat.mod_add_div (x.t + n) x.kind.returns.T
  have em := Nat.mod_add_div (x.t + m) x.kind.returns.T
  rw [ht] at en
  generalize (x.t + n) / x.kind.returns.T = qn at hd en
  generalize (x.t + m) / x.kind.returns.T = qm at hd em
  obtain ⟨k, hk⟩ := c.1
  have par := c.2
  have gT := g.kind.returns.pos
  have dg : g.kind.returns.d * (k : Int) = x.kind.returns.d := by
    have e : (g.kind.returns.T : Int) * x.kind.returns.d = (g.kind.returns.T : Int) * ((k : Int) * g.kind.returns.d) := by
      rw [par, hk, Int.natCast_mul, Int.mul_assoc]
    have := Int.eq_of_mul_eq_mul_left (by omega) e
    rw [this, Int.mul_comm]
  have tz : (n : Int) = m + (g.kind.returns.T : Int) * ((k : Int) * ((qn : Int) - qm)) := by
    have x1 := congrArg (fun z : Nat => (z : Int)) en
    have x2 := congrArg (fun z : Nat => (z : Int)) em
    simp only [Int.natCast_add, Int.natCast_mul] at x1 x2
    rw [← Int.mul_assoc, ← Int.natCast_mul, ← hk, Int.mul_sub]
    omega
  refine same_later g g rfl n m ((k : Int) * ((qn : Int) - qm)) s (by omega) ?_
  rw [← Int.mul_assoc, dg, Int.mul_sub]
  omega

def Moved (l l' : List PlacedGlider) (a b : Nat) (Y : Int) : Prop :=
  l'.map (advanceN a) = (l.map (advanceN b)).map (slide Y)

theorem follows (x x' : PlacedGlider) (a b : Nat) (Y : Int) (hx : advanceN a x' = slide Y (advanceN b x))
    (n m : Nat) (X : Int) (h : advanceN n x = slide X (advanceN m x')) :
    ∀ l l' : List PlacedGlider, Moved l l' a b Y → (∀ g ∈ l, Carries x g) →
      l.map (advanceN n) = (l'.map (advanceN m)).map (slide X) := by
  have key : ∀ g g' : PlacedGlider, advanceN a g' = slide Y (advanceN b g) →
      advanceN a (slide X (advanceN m g')) = slide (Y + X) (advanceN (b + m) g) := by
    intro g g' e
    rw [advanceN_slide, advanceN_advanceN, Nat.add_comm m a, ← advanceN_advanceN m a, e, advanceN_slide,
      advanceN_advanceN, slide_slide]
  have xs : advanceN (n + a) x = slide (Y + X) (advanceN (b + m) x) := by
    rw [← advanceN_advanceN, h]
    exact key x x' hx
  intro l
  induction l with
  | nil =>
    intro l' mv _
    cases l' with
    | nil => rfl
    | cons g' l' => simp [Moved] at mv
  | cons g l ih =>
    intro l' mv c
    cases l' with
    | nil => simp [Moved] at mv
    | cons g' l' =>
      simp only [Moved, List.map_cons, List.cons.injEq] at mv
      rw [List.map_cons, List.map_cons, List.map_cons,
        ih l' mv.2 (fun z hz => c z (List.mem_cons_of_mem _ hz))]
      congr 1
      refine advanceN_inj a _ _ ?_
      rw [advanceN_advanceN, key g g' mv.1]
      exact symmetry_carries x g (c g List.mem_cons_self) _ _ _ xs

theorem head_times (x y x' y' : PlacedGlider) (hkx : x'.kind = x.kind) (hky : y'.kind = y.kind)
    (hx : HasReading x.kind) (hy : HasReading y.kind)
    (hph : (x.rightPhase - y.leftPhase) % 14 = 0) (hph' : (x'.rightPhase - y'.leftPhase) % 14 = 0)
    (w w' : Int × Int) (r : Reads x y w) (r' : Reads x' y' w')
    (s : SamePair (kindPeriod x.kind) (kindPeriod y.kind) w w') :
    ∃ n m : Nat, ∃ X : Int, (n = 0 ∨ m = 0) ∧ advanceN n x = slide X (advanceN m x') ∧
      advanceN n y = slide X (advanceN m y') := by
  obtain ⟨j, k, e1, e2⟩ := same_worldlines x y x' y' hkx hky hx hy hph hph' w w' r r' s
  generalize hτ : (x'.t : Int) + (x.kind.returns.T : Int) * j - x.t = τ
  obtain ⟨n, m, hnm, h0⟩ : ∃ n m : Nat, (n : Int) - m = τ ∧ (n = 0 ∨ m = 0) :=
    ⟨τ.toNat, (-τ).toNat, by omega, by omega⟩
  generalize hX : x.d + x.kind.returns.d * j - x'.d = X
  refine ⟨n, m, X, h0, same_later x x' hkx n m j X (by omega) (by omega), ?_⟩
  refine same_later y y' hky n m k X ?_ ?_
  · rw [Int.mul_comm (y.kind.returns.T : Int)]
    rw [Int.mul_comm (x.kind.returns.T : Int)] at hτ
    omega
  · rw [Int.mul_comm y.kind.returns.d]
    rw [Int.mul_comm x.kind.returns.d] at hX
    omega

theorem moved_append (l l' r r' : List PlacedGlider) (n m : Nat) (X : Int)
    (h : l.map (advanceN n) = (l'.map (advanceN m)).map (slide X))
    (k : r.map (advanceN n) = (r'.map (advanceN m)).map (slide X)) :
    (l ++ r).map (advanceN n) = ((l' ++ r').map (advanceN m)).map (slide X) := by
  simp only [List.map_append, h, k]

theorem moved_member (l l' : List PlacedGlider) (a b : Nat) (Y : Int) (h : Moved l l' a b Y)
    (f : List PlacedGlider → Option PlacedGlider)
    (hf : ∀ (g : PlacedGlider → PlacedGlider) (s : List PlacedGlider), f (s.map g) = (f s).map g)
    (x x' : PlacedGlider) (e : f l = some x) (e' : f l' = some x') :
    advanceN a x' = slide Y (advanceN b x) := by
  have := congrArg f h
  rw [hf, List.map_map, hf, e, e'] at this
  exact Option.some.inj this

theorem moved_kind (x x' : PlacedGlider) (a b : Nat) (Y : Int) (h : advanceN a x' = slide Y (advanceN b x)) :
    x'.kind = x.kind := by
  rw [← (advanceN_spec a x').1, h]
  exact (advanceN_spec b x).1

theorem last_map (g : PlacedGlider → PlacedGlider) (s : List PlacedGlider) :
    (s.map g).getLast? = s.getLast?.map g := List.getLast?_map

theorem take_last_map (k : Nat) (g : PlacedGlider → PlacedGlider) (s : List PlacedGlider) :
    ((s.map g).take k).getLast? = ((s.take k).getLast?).map g := by
  rw [← List.map_take, List.getLast?_map]

theorem take_head_map (g : PlacedGlider → PlacedGlider) (s : List PlacedGlider) :
    (s.map g).head? = s.head?.map g := List.head?_map

theorem reach (l r l' r' : List PlacedGlider) (x y x' y' : PlacedGlider) (a b c d : Nat) (Y Z : Int)
    (lm : Moved l l' a b Y) (rm : Moved r r' c d Z)
    (ex : l.getLast? = some x) (ex' : l'.getLast? = some x') (ey : r.head? = some y) (ey' : r'.head? = some y')
    (hx : HasReading x.kind) (hy : HasReading y.kind)
    (hph : (x.rightPhase - y.leftPhase) % 14 = 0) (hph' : (x'.rightPhase - y'.leftPhase) % 14 = 0)
    (w w' : Int × Int) (rd : Reads x y w) (rd' : Reads x' y' w')
    (s : SamePair (kindPeriod x.kind) (kindPeriod y.kind) w w')
    (cl : ∀ g ∈ l, Carries x g) (cr : ∀ g ∈ r, Carries y g) :
    ∃ n m : Nat, ∃ X : Int, (n = 0 ∨ m = 0) ∧
      (l ++ r).map (advanceN n) = ((l' ++ r').map (advanceN m)).map (slide X) := by
  have xm := moved_member l l' a b Y lm _ last_map x x' ex ex'
  have ym := moved_member r r' c d Z rm _ take_head_map y y' ey ey'
  obtain ⟨n, m, X, h0, hx1, hy1⟩ := head_times x y x' y' (moved_kind _ _ _ _ _ xm) (moved_kind _ _ _ _ _ ym)
    hx hy hph hph' w w' rd rd' s
  exact ⟨n, m, X, h0, moved_append _ _ _ _ _ _ _
    (follows x x' a b Y xm n m X hx1 l l' lm cl) (follows y y' c d Z ym n m X hy1 r r' rm cr)⟩

def rowWidth (k : GliderKind) : Int :=
  match sideRows k with
  | some o => o.2 - o.1
  | none => 0

def widths : List PlacedGlider → Int
  | a :: b :: rest => rowWidth a.kind + widths (b :: rest)
  | _ => 0

def turn (k : GliderKind) : Int := k.gdef.pl - k.gdef.pr

def turns : List PlacedGlider → Int
  | a :: b :: rest => turn a.kind + turns (b :: rest)
  | _ => 0

def leftKey (g : PlacedGlider) (o : Int × Int) : Int := 3 * g.d - 2 * (0 - (g.t : Int)) + o.1

def rightKey (g : PlacedGlider) (o : Int × Int) : Int := 3 * g.d - 2 * (0 - (g.t : Int)) + o.2

theorem up_keys (p q : PlacedGlider) (u : Int) (h : upBetween 0 p q = some u) :
    ∃ x y, sideRows p.kind = some x ∧ sideRows q.kind = some y ∧ 14 * u = leftKey q y - rightKey p x := by
  cases hx : sideRows p.kind with
  | none => simp [upBetween, PlacedGlider.upKey, hx] at h
  | some x =>
    cases hy : sideRows q.kind with
    | none => simp [upBetween, PlacedGlider.upKey, hx, hy] at h
    | some y => exact ⟨x, y, rfl, rfl, up_read p q x y u hx hy h⟩

theorem path_keys : ∀ (rest : List PlacedGlider) (a b z : PlacedGlider) (v : Int), PathUp (a :: b :: rest) v →
    (b :: rest).getLast? = some z →
    ∃ u x y, sideRows a.kind = some x ∧ sideRows z.kind = some y ∧
      14 * u = leftKey z y - rightKey a x - widths (b :: rest) ∧ (v - u) % 6 = 0
  | [], a, b, z, v, h, e => by
    obtain ⟨u, hu, hv⟩ := h
    obtain ⟨x, y, hx, hy, k⟩ := up_keys a b u hu
    have : b = z := Option.some.inj e
    subst this
    refine ⟨u, x, y, hx, hy, ?_, hv⟩
    simp only [widths]; omega
  | c :: rest, a, b, z, v, h, e => by
    obtain ⟨u, hu, hv⟩ := h
    obtain ⟨x, y, hx, hy, k⟩ := up_keys a b u hu
    obtain ⟨u2, x2, y2, hx2, hy2, k2, m2⟩ :=
      path_keys rest b c z (v - u) hv (by rwa [List.getLast?_cons_cons] at e)
    have : x2 = y := Option.some.inj (hx2.symm.trans hy)
    subst this
    refine ⟨u + u2, x, y2, hx, hy2, ?_, by omega⟩
    have w : widths (b :: c :: rest) = (x2.2 - x2.1) + widths (c :: rest) := by
      show rowWidth b.kind + _ = _
      unfold rowWidth; rw [hy]
    unfold leftKey rightKey at k k2 ⊢
    omega

theorem path_turns : ∀ (rest : List PlacedGlider) (a b z : PlacedGlider), Joined (a :: b :: rest) →
    (b :: rest).getLast? = some z → (a.rightPhase - z.leftPhase - turns (b :: rest)) % 14 = 0
  | [], a, b, z, h, e => by
    have : b = z := Option.some.inj e
    subst this
    have := h.1
    simp only [turns]; omega
  | c :: rest, a, b, z, h, e => by
    have x := path_turns rest b c z h.2 (by rwa [List.getLast?_cons_cons] at e)
    have y := h.1
    have t : turns (b :: c :: rest) = turn b.kind + turns (c :: rest) := rfl
    have r : b.rightPhase = b.leftPhase - turn b.kind := by
      unfold PlacedGlider.rightPhase PlacedGlider.leftPhase turn; omega
    rw [t]; omega

theorem widths_kinds : ∀ s s' : List PlacedGlider, s.map (·.kind) = s'.map (·.kind) →
    widths s = widths s' ∧ turns s = turns s'
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], [_], _ => ⟨rfl, rfl⟩
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h
  | a :: b :: s, a' :: b' :: s', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := widths_kinds (b :: s) (b' :: s') (by simp only [List.map_cons, List.cons.injEq]; exact h.2)
    constructor
    · show rowWidth a.kind + widths (b :: s) = rowWidth a'.kind + widths (b' :: s')
      rw [h.1, ih.1]
    · show turn a.kind + turns (b :: s) = turn a'.kind + turns (b' :: s')
      rw [h.1, ih.2]

theorem moved_kinds (l l' : List PlacedGlider) (a b : Nat) (Y : Int) (h : Moved l l' a b Y) :
    l'.map (·.kind) = l.map (·.kind) := by
  have k : ∀ (n : Nat) (s : List PlacedGlider), (s.map (advanceN n)).map (·.kind) = s.map (·.kind) := by
    intro n s
    rw [List.map_map]
    exact List.map_congr_left (fun g _ => (advanceN_spec n g).1)
  have e := congrArg (List.map (·.kind)) h
  rw [k] at e
  rw [e, List.map_map]
  exact (List.map_congr_left (fun g _ => rfl)).trans (k b l)

theorem same_path (x x' : PlacedGlider) (ps ps' : List PlacedGlider) (z z' : PlacedGlider)
    (hkx : x'.kind = x.kind) (hkz : z'.kind = z.kind) (hk : ps'.map (·.kind) = ps.map (·.kind))
    (hx : HasReading x.kind) (hz : z.kind = .Ebar) (nc : sideCols x.kind = none)
    (period : (kindPeriod x.kind).1 = 0 ∧ (kindPeriod x.kind).2 = 1)
    (j : Joined (x :: ps)) (j' : Joined (x' :: ps'))
    (e : ps.getLast? = some z) (e' : ps'.getLast? = some z') (v v' : Int)
    (p : PathUp (x :: ps) v) (p' : PathUp (x' :: ps') v') (cl : v % 6 = v' % 6) :
    ∃ n m : Nat, ∃ X : Int, (n = 0 ∨ m = 0) ∧ advanceN n x = slide X (advanceN m x') ∧
      advanceN n z = slide X (advanceN m z') := by
  obtain ⟨b, s, rfl⟩ : ∃ b s, ps = b :: s := by
    cases ps with
    | nil => simp at e
    | cons b s => exact ⟨b, s, rfl⟩
  obtain ⟨b', s', rfl⟩ : ∃ b s, ps' = b :: s := by
    cases ps' with
    | nil => simp at e'
    | cons b s => exact ⟨b, s, rfl⟩
  obtain ⟨u, o, q, ho, hq, k1, m1⟩ := path_keys s x b z v p e
  obtain ⟨u', o', q', ho', hq', k1', m1'⟩ := path_keys s' x' b' z' v' p' e'
  have eo : o' = o := by rw [hkx] at ho'; exact Option.some.inj (ho'.symm.trans ho)
  have eq : q' = q := by rw [hkz] at hq'; exact Option.some.inj (hq'.symm.trans hq)
  subst eo eq
  have wk := widths_kinds _ _ hk
  have t1 := path_turns s x b z j e
  have t2 := path_turns s' x' b' z' j' e'
  have zr : HasReading z.kind := by rw [hz]; exact Or.inl rfl
  have hD : OnLattice (((x'.t : Int) - z'.t) - ((x.t : Int) - z.t)) ((z'.d - x'.d) - (z.d - x.d)) := by
    rw [wk.2] at t2
    unfold PlacedGlider.rightPhase PlacedGlider.leftPhase at t1 t2
    rw [hkx, hkz] at t2
    unfold OnLattice
    omega
  have up : upOf (((x'.t : Int) - z'.t) - ((x.t : Int) - z.t)) ((z'.d - x'.d) - (z.d - x.d)) = u' - u := by
    rw [wk.1] at k1'
    unfold leftKey rightKey at k1 k1'
    unfold OnLattice at hD
    unfold upOf
    omega
  have six : (kindPeriod z.kind).1.natAbs = 6 := by rw [hz]; decide
  have div : (kindPeriod z.kind).1 ∣ u' - u := by
    rw [← Int.natAbs_dvd, six]
    omega
  have sp : SamePair (kindPeriod x.kind) (kindPeriod z.kind) (u, 0) (u', 0) := by
    have c := Int.ediv_mul_cancel div
    generalize (u' - u) / (kindPeriod z.kind).1 = β at c
    refine ⟨-(β * (kindPeriod z.kind).2), β, ?_, ?_⟩
    · show u' - u = _ * (kindPeriod x.kind).1 + _
      rw [period.1, Int.mul_zero, Int.zero_add, c]
    · show (0 : Int) - 0 = _ * (kindPeriod x.kind).2 + _
      rw [period.2]; omega
  obtain ⟨j1, k2, e1, e2⟩ := worldlines_of_diff x z x' z' hx zr (u, 0) (u', 0) hD (fun _ _ => up)
    (fun c => by rw [nc] at c; simp at c) sp
  generalize hτ : (x'.t : Int) + (x.kind.returns.T : Int) * j1 - x.t = τ
  obtain ⟨n, m, hnm, h0⟩ : ∃ n m : Nat, (n : Int) - m = τ ∧ (n = 0 ∨ m = 0) :=
    ⟨τ.toNat, (-τ).toNat, by omega, by omega⟩
  generalize hX : x.d + x.kind.returns.d * j1 - x'.d = X
  refine ⟨n, m, X, h0, same_later x x' hkx n m j1 X (by omega) (by omega), ?_⟩
  refine same_later z z' hkz n m k2 X ?_ ?_
  · rw [Int.mul_comm (z.kind.returns.T : Int)]
    rw [Int.mul_comm (x.kind.returns.T : Int)] at hτ
    omega
  · rw [Int.mul_comm z.kind.returns.d]
    rw [Int.mul_comm x.kind.returns.d] at hX
    omega

theorem reach_path (l r l' r' : List PlacedGlider) (x z x' z' : PlacedGlider) (a b c d : Nat) (Y Z : Int)
    (lm : Moved l l' a b Y) (rm : Moved r r' c d Z)
    (ex : l.getLast? = some x) (ex' : l'.getLast? = some x')
    (ez : (r.take 4).getLast? = some z) (ez' : (r'.take 4).getLast? = some z')
    (hx : HasReading x.kind) (hz : z.kind = .Ebar) (nc : sideCols x.kind = none)
    (period : (kindPeriod x.kind).1 = 0 ∧ (kindPeriod x.kind).2 = 1)
    (j : Joined (x :: r.take 4)) (j' : Joined (x' :: r'.take 4)) (v v' : Int)
    (p : PathUp (x :: r.take 4) v) (p' : PathUp (x' :: r'.take 4) v') (same : v % 6 = v' % 6)
    (cl : ∀ g ∈ l, Carries x g) (cr : ∀ g ∈ r, Carries z g) :
    ∃ n m : Nat, ∃ X : Int, (n = 0 ∨ m = 0) ∧
      (l ++ r).map (advanceN n) = ((l' ++ r').map (advanceN m)).map (slide X) := by
  have xm := moved_member l l' a b Y lm _ last_map x x' ex ex'
  have zm := moved_member r r' c d Z rm (fun s => (s.take 4).getLast?) (take_last_map 4) z z' ez ez'
  have kinds : (r'.take 4).map (·.kind) = (r.take 4).map (·.kind) := by
    rw [List.map_take, List.map_take, moved_kinds r r' c d Z rm]
  obtain ⟨n, m, X, h0, hx1, hz1⟩ := same_path x x' _ _ z z' (moved_kind _ _ _ _ _ xm) (moved_kind _ _ _ _ _ zm)
    kinds hx hz nc period j j' ez ez' v v' p p' same
  exact ⟨n, m, X, h0, moved_append _ _ _ _ _ _ _
    (follows x x' a b Y xm n m X hx1 l l' lm cl) (follows z z' c d Z zm n m X hz1 r r' rm cr)⟩

theorem flies_run (gs : List PlacedGlider) (h : Flies gs) (n : Nat) (ne : gs ≠ []) :
    evolve n (rowOf gs) = rowOf (gs.map (advanceN n)) := by
  cases gs with
  | nil => exact absurd rfl ne
  | cons a rest => exact h n

theorem flies_one (gs : List PlacedGlider) (h : Flies gs) (m : Nat) (ne : gs ≠ []) :
    step (rowOf (gs.map (advanceN m))) = rowOf (gs.map (advanceN (m + 1))) := by
  rw [← flies_run gs h m ne, ← flies_run gs h (m + 1) ne]
  rfl

theorem lo_le_hi (g : PlacedGlider) : g.lo ≤ g.hi := by
  show g.lo ≤ g.lo + (g.entry.2.2 : Int)
  omega

theorem junction (x y : PlacedGlider) (ys : List PlacedGlider) (hxy : x.hi ≤ y.lo) :
    ∀ as : List PlacedGlider, Joined (as ++ x :: y :: ys) → Apart 0 (as ++ [x]) →
      (∀ a, (as ++ [x]).head? = some a → a.hi ≤ x.hi) ∧
      (∀ i, i < y.lo → rowOf (as ++ x :: y :: ys) i = rowOf (as ++ [x]) i) ∧
      (∀ i, x.hi ≤ i → rowOf (as ++ x :: y :: ys) i = rowOf (y :: ys) i)
  | [], j, _ => by
    refine ⟨fun a e => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have : x = a := Option.some.inj e
      subst this; exact Int.le_refl _
    · show Crossing.row x.leftPhase (x :: y :: ys) i = Crossing.row x.leftPhase [x] i
      rw [cons_left x y ys i hi, one_row]
    · exact cons_right x y ys hxy j.1 i hi
  | [a], j, o => by
    obtain ⟨-, l, r⟩ := junction x y ys hxy [] j.2 trivial
    have hax : a.hi ≤ x.lo := by have h : a.hi + 0 ≤ x.lo := o.1; omega
    have xx := lo_le_hi x
    refine ⟨fun a' e => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have : a = a' := Option.some.inj e
      subst this; omega
    · show Crossing.row a.leftPhase (a :: x :: y :: ys) i = Crossing.row a.leftPhase [a, x] i
      by_cases h : i < a.hi
      · rw [cons_left a x _ i (by omega), cons_left a x [] i (by omega)]
      · rw [cons_right a x _ hax j.1 i (by omega), cons_right a x [] hax j.1 i (by omega)]
        exact l i hi
    · show Crossing.row a.leftPhase (a :: x :: y :: ys) i = _
      rw [cons_right a x _ hax j.1 i (by omega)]
      exact r i hi
  | a :: b :: as, j, o => by
    obtain ⟨le, l, r⟩ := junction x y ys hxy (b :: as) j.2 o.2
    have hab : a.hi ≤ b.lo := by have h : a.hi + 0 ≤ b.lo := o.1; omega
    have bb := lo_le_hi b
    have bx := le b rfl
    refine ⟨fun a' e => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have : a = a' := Option.some.inj e
      subst this; omega
    · show Crossing.row a.leftPhase (a :: b :: (as ++ x :: y :: ys)) i =
        Crossing.row a.leftPhase (a :: b :: (as ++ [x])) i
      by_cases h : i < a.hi
      · rw [cons_left a b _ i (by omega), cons_left a b _ i (by omega)]
      · rw [cons_right a b _ hab j.1 i (by omega), cons_right a b _ hab j.1 i (by omega)]
        exact l i hi
    · show Crossing.row a.leftPhase (a :: b :: (as ++ x :: y :: ys)) i = _
      rw [cons_right a b _ hab j.1 i (by omega)]
      exact r i hi

theorem flies_together (as ys : List PlacedGlider) (x y : PlacedGlider) (n : Nat)
    (j : Joined (as ++ x :: y :: ys)) (fl : Flies (as ++ [x])) (fr : Flies (y :: ys))
    (order : ∀ m, m ≤ n → Apart 0 ((as ++ [x]).map (advanceN m)))
    (far : ∀ m, m ≤ n → 4 ≤ gap x y m) : FliesFor n ((as ++ x :: y :: ys)) := by
  have split : ∀ m, m ≤ n →
      (∀ i, i < (advanceN m y).lo →
        rowOf ((as ++ x :: y :: ys).map (advanceN m)) i = rowOf ((as ++ [x]).map (advanceN m)) i) ∧
      (∀ i, (advanceN m x).hi ≤ i →
        rowOf ((as ++ x :: y :: ys).map (advanceN m)) i = rowOf ((y :: ys).map (advanceN m)) i) := by
    intro m hm
    have g := far m hm
    unfold gap at g
    have jm := joined_advance m _ j
    have om := order m hm
    rw [List.map_append, List.map_cons, List.map_cons] at jm
    rw [List.map_append, List.map_singleton] at om
    have h := junction _ _ _ (show (advanceN m x).hi ≤ (advanceN m y).lo by omega) _ jm om
    rw [List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_singleton]
    exact h.2
  have ne : as ++ [x] ≠ [] := by simp
  intro k
  induction k with
  | zero =>
    intro _
    have e : (as ++ x :: y :: ys).map (advanceN 0) = as ++ x :: y :: ys := List.map_id' _
    rw [e]; rfl
  | succ k ih =>
    intro hk
    have g0 := far k (by omega)
    have g1 := far (k + 1) hk
    unfold gap at g0 g1
    have nx := advance_one (advanceN k x)
    have ny := advance_one (advanceN k y)
    rw [← advanceN_succ] at nx ny
    have s0 := split k (by omega)
    have s1 := split (k + 1) hk
    show step (evolve k (rowOf (as ++ x :: y :: ys))) = _
    rw [ih (by omega)]
    funext i
    by_cases h : i + 1 < (advanceN k y).lo ∧ i < (advanceN (k + 1) y).lo
    · rw [s1.1 i h.2, ← flies_one _ fl k ne]
      simp only [step, s0.1 (i - 1) (by omega), s0.1 i (by omega), s0.1 (i + 1) (by omega)]
    · rw [s1.2 i (by omega), ← flies_one _ fr k (List.cons_ne_nil _ _)]
      simp only [step, s0.2 (i - 1) (by omega), s0.2 i (by omega), s0.2 (i + 1) (by omega)]

theorem far_closing (x y : PlacedGlider) (n : Nat) (hs : widening x y ≤ 0)
    (h : ∀ k, k ≤ period x y → 4 ≤ gap x y (n + k)) (m : Nat) (hm : m ≤ n) : 4 ≤ gap x y m := by
  have P := period_pos x y
  have d := Nat.mod_add_div (n - m + (period x y - 1)) (period x y)
  have l := Nat.mod_lt (n - m + (period x y - 1)) P
  generalize hq : (n - m + (period x y - 1)) / period x y = q at d
  rw [Nat.mul_comm] at d
  have e := gap_periods x y m q
  have z := h (m + q * period x y - n) (by omega)
  rw [show n + (m + q * period x y - n) = m + q * period x y by omega] at z
  have w := Int.mul_nonneg (Int.natCast_nonneg q) (show 0 ≤ -widening x y by omega)
  rw [Int.mul_neg] at w
  omega

theorem gap_of_slid (x y x0 y0 : PlacedGlider) (n k : Nat) (X : Int) (ex : advanceN n x = slide X x0)
    (ey : advanceN n y = slide X y0) : gap x y (n + k) = gap x0 y0 k := by
  unfold gap
  rw [← advanceN_advanceN k n x, ← advanceN_advanceN k n y, ex, ey, advanceN_slide, advanceN_slide,
    slide_eq_moveBy, slide_eq_moveBy, moveBy_lo, moveBy_hi]
  omega

theorem flies_up_to (as ys : List PlacedGlider) (x y x0 y0 : PlacedGlider) (n : Nat) (X : Int)
    (j : Joined (as ++ x :: y :: ys)) (fl : Flies (as ++ [x])) (fr : Flies (y :: ys))
    (order : ∀ m, m ≤ n → Apart 0 ((as ++ [x]).map (advanceN m)))
    (hs : widening x y ≤ 0) (ex : advanceN n x = slide X x0) (ey : advanceN n y = slide X y0)
    (clear : ∀ k, k ≤ period x0 y0 → 4 ≤ gap x0 y0 k) : FliesFor n (as ++ x :: y :: ys) := by
  have kx : x0.kind = x.kind := by
    have := (advanceN_spec n x).1
    rw [ex] at this
    exact this
  have ky : y0.kind = y.kind := by
    have := (advanceN_spec n y).1
    rw [ey] at this
    exact this
  have P : period x0 y0 = period x y := by unfold period; rw [kx, ky]
  refine flies_together as ys x y n j fl fr order (fun m hm => far_closing x y n hs (fun k hk => ?_) m hm)
  rw [gap_of_slid x y x0 y0 n k X ex ey]
  exact clear k (by omega)

end Meeting

end Rule110
