import Rule110.Run.Cluster.ReadsN
import Rule110.Run.Tile

namespace Rule110

namespace Borders

open Check Free Clauses Margins Hand ReadN

def stripLoopF (f : Nat → Int) (wa : Int) (N : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n + 1, t, wl, wr => stripOk (f t) wa N t wl wr && stripLoopF f wa N n (t + 1) (bitStep N wl) (bitStep N wr)

def stripF (inp inp' : List PlacedGlider) (Tm : Nat) (f : Nat → Int) : Bool :=
  let fr := Check.frame inp Tm
  stripLoopF f fr.a fr.N (Tm + 1) 0 (placeBits (leftEther inp) (inp.map Crossing.piece) fr.a fr.N)
    (placeBits (leftEther inp') (inp'.map Crossing.piece) fr.a fr.N)

theorem stripLoopF_spec (f : Nat → Int) (wa : Int) (N : Nat) : ∀ (n t wl wr : Nat),
    stripLoopF f wa N n t wl wr = true →
    ∀ k, k < n → stripOk (f (t + k)) wa N (t + k) (bitRun N k wl) (bitRun N k wr) = true
  | 0, _, _, _, _, k, hk => by omega
  | n + 1, t, wl, wr, h, k, hk => by
    simp only [stripLoopF, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      have x := stripLoopF_spec f wa N n (t + 1) _ _ h.2 k (by omega)
      rw [bitRun_succ', bitRun_succ', show t + 1 + k = t + (k + 1) by omega] at x
      exact x

def Joins (L R : List PlacedGlider) (T : Nat) (b : Nat → Int) : Prop :=
  (∀ t, b t - 1 ≤ b (t + 1) ∧ b (t + 1) ≤ b t + 1) ∧ ∀ t, t ≤ T →
    (∀ x, b t - 2 ≤ x → x ≤ b t + 3 → evolve t (rowOf L) x = evolve t (rowOf R) x) ∧
    (∀ x, b t - 14 < x → x ≤ b t →
      spatial (fun y => if y ≤ b t then evolve t (rowOf L) y else evolve t (rowOf R) y) x 14 ≠ spatialF)

theorem joins_of (L R : List PlacedGlider) (ne : L ≠ []) (ne' : R ≠ []) (T : Nat) (f : Nat → Int)
    (slow : ∀ t, f t - 1 ≤ f (t + 1) ∧ f (t + 1) ≤ f t + 1) (h : stripF L R T f = true) : Joins L R T f := by
  refine ⟨slow, fun t ht => ?_⟩
  unfold stripF at h
  have s := stripLoopF_spec _ _ _ _ _ _ _ h t (by omega)
  rw [Nat.zero_add] at s
  exact strip_at L R ne ne' _ _ t _ s

def e : PlacedGlider := (((blockDesign.chain [.G]).map Part.toPlaced).head?).getD p

def l0 : List PlacedGlider := l.map (Meeting.slide (-7))

def before : List PlacedGlider := l0 ++ [e]

def reading : List PlacedGlider := l ++ cluster [.G]

def bent (t : Nat) : Int := if t ≤ 600 then (1350 - 10 * (t : Int)) / 30 else (1350 - 6000 - 8 * ((t : Int) - 600)) / 30

theorem preceding_layout : e.kind = .Ebar ∧ joinedB (before ++ cluster [.G]) = true ∧
    apartB (before ++ cluster [.G]) = true ∧ e.hi ≤ bent 0 ∧ bent 0 < p.lo := by
  decide +kernel

theorem preceding_checked : stripF before reading (run.T + 30) bent = true := by
  decide +kernel

theorem preceding : Joins before reading (run.T + 30) bent :=
  joins_of _ _ (by simp [before]) (by simp [reading, l]) _ _
    (fun t => by unfold bent; split <;> split <;> omega) preceding_checked

def n : PlacedGlider := Check.glider (prev 10 (tape.getD 0 (.C2, 0, 0)))

def es : List PlacedGlider := [Hand.back run.T i1, Hand.back run.T i2]

def beside : List PlacedGlider := n :: es

def side (t : Nat) : Int := c1.lo - 13 + (min 24 (t - 950) : Nat)

theorem beside_layout : joinedB beside = true ∧ apartB beside = true ∧ overBetween n c1 = some 10 ∧
    es.map (fun g => Check.code (advanceN run.T g)) = [i1, i2].map Check.code ∧ n.hi ≤ side 0 ∧ side 0 < c1.lo := by
  decide +kernel

theorem beside_checked : stripF beside reading (run.T + 30) side = true := by
  decide +kernel

theorem neighbour : Joins beside reading (run.T + 30) side :=
  joins_of _ _ (by simp [beside]) (by simp [reading, l]) _ _
    (fun t => by unfold side; omega) beside_checked

theorem handover_all (L R : List PlacedGlider) (_ne : L ≠ []) (_ne' : R ≠ []) (lo hi : Int) (f : Nat → Int)
    (Tm q : Nat) (v : Int) (qpos : 0 < q) (first : lo ≤ f 0 ∧ f 0 < hi)
    (slow : ∀ t, f t - 1 ≤ f (t + 1) ∧ f (t + 1) ≤ f t + 1) (early : Joins L R (Tm + q) f)
    (shift : ∀ s, Tm ≤ s → f (s + q) = f s - v)
    (perL : ∀ s, Tm ≤ s → ∀ x, f (s + q) - 14 < x → x ≤ f (s + q) + 13 →
      evolve (s + q) (rowOf L) x = evolve s (rowOf L) (x + v))
    (perR : ∀ s, Tm ≤ s → ∀ x, f (s + q) - 14 < x → x ≤ f (s + q) + 13 →
      evolve (s + q) (rowOf R) x = evolve s (rowOf R) (x + v)) : Clauses.Handover L R lo hi f := by
  have all : ∀ t,
      (∀ x, f t - 2 ≤ x → x ≤ f t + 3 → evolve t (rowOf L) x = evolve t (rowOf R) x) ∧
      (∀ x, f t - 14 < x → x ≤ f t →
        spatial (fun y => if y ≤ f t then evolve t (rowOf L) y else evolve t (rowOf R) y) x 14 ≠ spatialF) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases c : t ≤ Tm + q
      · exact early.2 t c
      obtain ⟨s, rfl⟩ : ∃ s, t = s + q := ⟨t - q, by omega⟩
      have back := shift s (by omega)
      have e : ∀ y, f (s + q) - 14 < y → y ≤ f (s + q) + 13 →
          evolve (s + q) (rowOf L) y = evolve s (rowOf L) (y + v) ∧
          evolve (s + q) (rowOf R) y = evolve s (rowOf R) (y + v) :=
        fun y a b => ⟨perL s (by omega) y a b, perR s (by omega) y a b⟩
      obtain ⟨h1, h2⟩ := ih s (by omega)
      constructor
      · intro x x1 x2
        rw [(e x (by omega) (by omega)).1, (e x (by omega) (by omega)).2]
        exact h1 _ (by omega) (by omega)
      · intro x x1 x2 hs
        refine h2 (x + v) (by omega) (by omega) (Eq.trans ?_ hs)
        unfold spatial
        apply List.map_congr_left
        intro k hk
        have k14 := List.mem_range.mp hk
        have y := e (x + k) (by omega) (by omega)
        show (if x + v + (k : Int) ≤ f s then evolve s (rowOf L) (x + v + (k : Int))
            else evolve s (rowOf R) (x + v + (k : Int))) =
          (if x + (k : Int) ≤ f (s + q) then evolve (s + q) (rowOf L) (x + (k : Int))
            else evolve (s + q) (rowOf R) (x + (k : Int)))
        rw [y.1, y.2, show x + v + (k : Int) = x + k + v by omega]
        by_cases d : x + (k : Int) ≤ f (s + q)
        · rw [ite_eq_left d, ite_eq_left (by omega)]
        · rw [ite_eq_right d, ite_eq_right (by omega)]
  exact ⟨first.1, first.2, slow, fun t => (all t).1, fun t => (all t).2⟩

theorem lo_from (g : PlacedGlider) (B : Int) (right : 0 ≤ g.kind.returns.d)
    (h : ∀ r, r < g.kind.returns.T → B ≤ (advanceN r g).lo) (n : Nat) : B ≤ (advanceN n g).lo := by
  have a := h _ (Nat.mod_lt n g.kind.returns.pos)
  have m := Int.mul_nonneg right (Int.natCast_nonneg (n / g.kind.returns.T))
  rw [period_slide g n]
  have y : ∀ (X : Int) (p : PlacedGlider), (Meeting.slide X p).lo = p.lo + X := by
    intro X p
    show p.d + X + p.entry.1 = p.d + p.entry.1 + X
    omega
  rw [y]
  omega

theorem hi_to (g : PlacedGlider) (B : Int) (left : g.kind.returns.d ≤ 0)
    (h : ∀ r, r < g.kind.returns.T → (advanceN r g).hi ≤ B) (n : Nat) : (advanceN n g).hi ≤ B := by
  have a := h _ (Nat.mod_lt n g.kind.returns.pos)
  have m := Int.mul_le_mul_of_nonneg_right left (Int.natCast_nonneg (n / g.kind.returns.T))
  rw [Int.zero_mul] at m
  rw [period_slide g n]
  have y : (Meeting.slide (g.kind.returns.d * ((n / g.kind.returns.T : Nat) : Int))
      (advanceN (n % g.kind.returns.T) g)).hi =
      (advanceN (n % g.kind.returns.T) g).hi + g.kind.returns.d * ((n / g.kind.returns.T : Nat) : Int) :=
    moveBy_hi _ _
  rw [y]
  omega

theorem run_after {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (m : Meeting T eL eR inp out) (n : Nat) :
    evolve (n + T) (rowOf inp) = rowOf (out.map (advanceN n)) := by
  rw [evolve_add, m.run]
  have ne := m.outNonempty
  have fl := m.outFlies
  cases out with
  | nil => exact absurd rfl ne
  | cons a l => exact fl n

theorem slid_row (g : PlacedGlider) (h : keptB g = true) (n : Nat) (x : Int) :
    rowOf [advanceN (n + 30) g] x = rowOf [advanceN n g] (x + 8) := by
  rw [kept_period g h]
  have e : [Meeting.slide (-8) (advanceN n g)] = [advanceN n g].map (Meeting.slide (-8)) := rfl
  rw [e, rowOf_slide (-8) (by simp)]
  show rowOf _ (x - -8) = _
  rfl

def e' : PlacedGlider := Passes.crossed TileC2.b TileC2.Z 4 e

def crossedOut : List PlacedGlider := (e' :: l0.map (Passes.moved TileC2.a TileC2.Y)).map (advanceN run.T)

def edgesFrom (inp : List PlacedGlider) (f : Check.Frame) : Nat → Nat → Nat → List (Int × Int)
  | 0, _, _ => []
  | k + 1, t, w => rawEdges inp f t w :: edgesFrom inp f k (t + 1) (bitStep f.N w)

found lrun : Check.Data :=
  ⟨run.T, envelope (edgesFrom before (Check.frame before run.T) (run.T + 1) 0
    (Check.start before (Check.frame before run.T))), crossedOut.map Check.code⟩

def u : PlacedGlider := Check.glider (lrun.out.getD 0 (.Ebar, 0, 0))

def c : PlacedGlider := Check.glider (lrun.out.getD 1 (.C2, 0, 0))

def cs : List PlacedGlider := (lrun.out.drop 2).map Check.glider

theorem lout : lrun.out.map Check.glider = u :: c :: cs := by
  have h : lrun.out = lrun.out.getD 0 (.Ebar, 0, 0) :: lrun.out.getD 1 (.C2, 0, 0) :: lrun.out.drop 2 := by
    decide +kernel
  conv => lhs; rw [h]
  rfl

theorem lchecked : meetingB before lrun = true := by
  decide +kernel

theorem lmeets : Meeting lrun.T (edgeL lrun) (edgeR lrun) before (u :: c :: cs) := by
  have w := out_wide (lrun.out.map Check.glider) (by decide +kernel) (by decide +kernel)
  have m := meeting_sound _ _ lchecked w.1 w.2
  rwa [lout] at m

theorem lT : lrun.T = run.T := by
  decide +kernel

theorem preceding_all : Clauses.Handover before reading e.hi p.lo bent := by
  have slow : ∀ t, bent t - 1 ≤ bent (t + 1) ∧ bent (t + 1) ≤ bent t + 1 :=
    fun t => by unfold bent; split <;> split <;> omega
  have T : run.T = 1185 := by decide +kernel
  have shift : ∀ s, run.T ≤ s → bent (s + 30) = bent s - 8 := fun s hs => by
    unfold bent
    split <;> split <;> omega
  have low : ∀ s, run.T ≤ s → bent (s + 30) ≤ -318 := fun s hs => by
    unfold bent
    split <;> omega
  have ku : keptB u = true := by decide +kernel
  have k1 : keptB i1 = true := by decide +kernel
  have k2 : keptB i2 = true := by decide +kernel
  have dc : 0 ≤ c.kind.returns.d := by decide +kernel
  have dr : 0 ≤ rej.kind.returns.d := by decide +kernel
  have fc : ∀ n, -200 ≤ (advanceN n c).lo := lo_from c _ dc (by decide +kernel)
  have fr : ∀ n, -200 ≤ (advanceN n rej).lo := lo_from rej _ dr (by decide +kernel)
  refine handover_all _ _ (by simp [before]) (by simp [reading, l]) _ _ _ run.T 30 8 (by omega)
    ⟨preceding_layout.2.2.2.1, preceding_layout.2.2.2.2⟩ slow preceding shift ?_ ?_
  · intro s hs x _ hx
    have b := low s hs
    obtain ⟨n, rfl⟩ : ∃ n, s = n + lrun.T := ⟨s - lrun.T, by rw [lT]; omega⟩
    rw [show n + lrun.T + 30 = (n + 30) + lrun.T by omega, run_after lmeets, run_after lmeets]
    have at' : ∀ k, rowOf ((u :: c :: cs).map (advanceN k)) = rowOf (advanceN k u :: advanceN k c :: cs.map (advanceN k)) :=
      fun _ => rfl
    have one : ∀ (k : Nat) (y : Int), y < -200 →
        rowOf (advanceN k u :: advanceN k c :: cs.map (advanceN k)) y = rowOf [advanceN k u] y :=
      fun k y hy => rowOf_before (advanceN k u) [] (advanceN k c) _ y (by have := fc k; omega)
    rw [at', at', one _ _ (by omega), one _ _ (by omega)]
    exact slid_row u ku n x
  · intro s hs x _ hx
    have b := low s hs
    obtain ⟨n, rfl⟩ : ∃ n, s = n + run.T := ⟨s - run.T, by omega⟩
    have m : Meeting run.T (edgeL run) (edgeR run) reading [i1, i2, rej] := meets
    rw [show n + run.T + 30 = (n + 30) + run.T by omega, run_after m, run_after m]
    have two : ∀ (k : Nat) (y : Int), y < -200 →
        rowOf ([i1, i2, rej].map (advanceN k)) y = rowOf [advanceN k i1, advanceN k i2] y :=
      fun k y hy => rowOf_before (advanceN k i1) [advanceN k i2] (advanceN k rej) [] y (by have := fr k; omega)
    rw [two _ _ (by omega), two _ _ (by omega)]
    have e2 : [advanceN (n + 30) i1, advanceN (n + 30) i2] = [advanceN n i1, advanceN n i2].map (Meeting.slide (-8)) := by
      rw [kept_period i1 k1, kept_period i2 k2]
      rfl
    rw [e2, rowOf_slide (-8) (by simp)]
    show rowOf _ (x - -8) = _
    rfl

def stop2 (gs : List PlacedGlider) : Bool := (gs.map (·.kind) == [.Ebar, .Ebar, .C2]) && joinedB gs

found nrun : Check.Data := search beside 2000 stop2

def a1 : PlacedGlider := Check.glider (nrun.out.getD 0 (.Ebar, 0, 0))

def a2 : PlacedGlider := Check.glider (nrun.out.getD 1 (.Ebar, 0, 0))

def m : PlacedGlider := Check.glider (nrun.out.getD 2 (.C2, 0, 0))

theorem nout : nrun.out.map Check.glider = [a1, a2, m] := by
  have h : nrun.out = [nrun.out.getD 0 (.Ebar, 0, 0), nrun.out.getD 1 (.Ebar, 0, 0), nrun.out.getD 2 (.C2, 0, 0)] := by
    decide +kernel
  conv => lhs; rw [h]
  rfl

theorem nchecked : meetingB beside nrun = true := by
  decide +kernel

theorem nmeets : Meeting nrun.T (edgeL nrun) (edgeR nrun) beside [a1, a2, m] := by
  have w := out_wide (nrun.out.map Check.glider) (by decide +kernel) (by decide +kernel)
  have mm := meeting_sound _ _ nchecked w.1 w.2
  rwa [nout] at mm

theorem last_three (a b d : PlacedGlider) (y : Int) (ha : a.hi ≤ y) (hb : b.hi ≤ y) (hd : d.hi ≤ y) :
    rowOf [a, b, d] y = etherRow (y + d.rightPhase) := by
  have u : ∀ (P : Int) (g : PlacedGlider) (r : List PlacedGlider), g.hi ≤ y →
      Crossing.row P (g :: r) y = Crossing.row g.rightPhase r y := by
    intro P g r h
    have := lo_hi g
    show (if y < g.lo then _ else if y < g.hi then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  show Crossing.row a.leftPhase [a, b, d] y = _
  rw [u _ a _ ha, u _ b _ hb, u _ d _ hd]
  rfl

theorem between (a b d : PlacedGlider) (y : Int) (ha : a.hi ≤ y) (hb : b.hi ≤ y) (hd : y < d.lo) :
    rowOf [a, b, d] y = etherRow (y + b.rightPhase) := by
  have u : ∀ (P : Int) (g : PlacedGlider) (r : List PlacedGlider), g.hi ≤ y →
      Crossing.row P (g :: r) y = Crossing.row g.rightPhase r y := by
    intro P g r h
    have := lo_hi g
    show (if y < g.lo then _ else if y < g.hi then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  show Crossing.row a.leftPhase [a, b, d] y = _
  rw [u _ a _ ha, u _ b _ hb, Free.head_row _ _ _ _ hd]

theorem neighbour_all : Clauses.Handover beside reading n.hi c1.lo side := by
  have slow : ∀ t, side t - 1 ≤ side (t + 1) ∧ side (t + 1) ≤ side t + 1 := fun t => by unfold side; omega
  have T : run.T = 1185 := by decide +kernel
  have nT : nrun.T ≤ run.T := by decide +kernel
  have at0 : c1.lo = -112 := by decide +kernel
  have flat : ∀ s, run.T ≤ s → side s = -101 := fun s hs => by unfold side; omega
  have d1 : a1.kind.returns.d ≤ 0 := by decide +kernel
  have d2 : a2.kind.returns.d ≤ 0 := by decide +kernel
  have dm : m.kind.returns.d ≤ 0 := by decide +kernel
  have e1 : i1.kind.returns.d ≤ 0 := by decide +kernel
  have e2 : i2.kind.returns.d ≤ 0 := by decide +kernel
  have dr : 0 ≤ rej.kind.returns.d := by decide +kernel
  have h1 : ∀ k, (advanceN k a1).hi ≤ -115 := hi_to a1 _ d1 (by decide +kernel)
  have h2 : ∀ k, (advanceN k a2).hi ≤ -115 := hi_to a2 _ d2 (by decide +kernel)
  have hm : ∀ k, (advanceN k m).hi ≤ -115 := hi_to m _ dm (by decide +kernel)
  have g1 : ∀ k, (advanceN k i1).hi ≤ -115 := hi_to i1 _ e1 (by decide +kernel)
  have g2 : ∀ k, (advanceN k i2).hi ≤ -115 := hi_to i2 _ e2 (by decide +kernel)
  have fr : ∀ k, -80 ≤ (advanceN k rej).lo := lo_from rej _ dr (by decide +kernel)
  have eth : ∀ (g : PlacedGlider) (k : Nat) (y : Int),
      etherRow (y + (advanceN (k + 7) g).rightPhase) = etherRow (y + (advanceN k g).rightPhase) := by
    intro g k y
    apply etherRow_congr
    have a := (Free.advanceN_sides (k + 7) g).1
    have b := (Free.advanceN_sides k g).1
    omega
  refine handover_all _ _ (by simp [beside]) (by simp [reading, l]) _ _ _ run.T 7 0 (by omega)
    ⟨beside_layout.2.2.2.2.1, beside_layout.2.2.2.2.2⟩ slow
    ⟨slow, fun t ht => neighbour.2 t (by omega)⟩ (fun s hs => by rw [flat s hs, flat (s + 7) (by omega)]; omega) ?_ ?_
  · intro s hs x x1 _
    rw [flat (s + 7) (by omega)] at x1
    obtain ⟨k, rfl⟩ : ∃ k, s = k + nrun.T := ⟨s - nrun.T, by omega⟩
    rw [show k + nrun.T + 7 = (k + 7) + nrun.T by omega, run_after nmeets, run_after nmeets, Int.add_zero]
    have at' : ∀ j, rowOf ([a1, a2, m].map (advanceN j)) x = etherRow (x + (advanceN j m).rightPhase) :=
      fun j => last_three _ _ _ x (by have := h1 j; omega) (by have := h2 j; omega) (by have := hm j; omega)
    rw [at', at']
    exact eth m k x
  · intro s hs x x1 x2
    rw [flat (s + 7) (by omega)] at x1 x2
    obtain ⟨k, rfl⟩ : ∃ k, s = k + run.T := ⟨s - run.T, by omega⟩
    have mt : Meeting run.T (edgeL run) (edgeR run) reading [i1, i2, rej] := meets
    rw [show k + run.T + 7 = (k + 7) + run.T by omega, run_after mt, run_after mt, Int.add_zero]
    have at' : ∀ j, rowOf ([i1, i2, rej].map (advanceN j)) x = etherRow (x + (advanceN j i2).rightPhase) :=
      fun j => between _ _ _ x (by have := g1 j; omega) (by have := g2 j; omega) (by have := fr j; omega)
    rw [at', at']
    exact eth i2 k x

end Borders

end Rule110
