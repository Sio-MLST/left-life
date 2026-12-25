import Rule110.Run.Passes
import Rule110.Run.Crossings

namespace Rule110

namespace TileC2

open Check Free Passes CrossC2

def loC2 (t : Nat) : Int := (Check.glider (GliderKind.C2, t, 0)).entry.1

theorem c2_lo (g : PlacedGlider) (h : g.kind = .C2) (n : Nat) :
    (advanceN n g).lo = g.d + loC2 ((g.t + n) % 7) := by
  have k : (advanceN n g).kind = .C2 := (advanceN_spec n g).1.trans h
  have d : (advanceN n g).d = g.d := c2_d g h n
  have T : GliderKind.C2.returns.T = 7 := by decide +kernel
  have tt : (advanceN n g).t = (g.t + n) % 7 := by rw [(advanceN_spec n g).2.1, h, T]
  have key : ∀ p : PlacedGlider, p.kind = .C2 → p.lo = p.d + loC2 p.t := by
    intro p hp
    obtain ⟨kk, t, ht, pd⟩ := p
    simp only at hp
    subst hp
    have e : (Check.glider (GliderKind.C2, t, 0)).entry = (PlacedGlider.mk .C2 t ht pd).entry := by
      unfold PlacedGlider.entry Check.glider
      simp only [Nat.mod_eq_of_lt ht]
    show pd + (PlacedGlider.mk .C2 t ht pd).entry.1 = pd + loC2 t
    unfold loC2
    rw [e]
  rw [key _ k, d, tt]

def cut : Nat := 263

def out2 : List PlacedGlider :=
  [moved (30 * ((run.T - cut) / 30 + 1) - (run.T - cut)) (8 * (((run.T - cut) / 30 + 1 : Nat) : Int)) e',
    advanceN (7 * ((run.T - cut) / 7 + 1) - (run.T - cut)) c']

found run2 : Check.Data := ⟨cut, run.edges.take (cut + 1), out2.map Check.code⟩

def e2 : PlacedGlider := Check.glider (run2.out.getD 0 (GliderKind.Ebar, 0, 0))

def c2 : PlacedGlider := Check.glider (run2.out.getD 1 (GliderKind.C2, 0, 0))

theorem out2_eq : run2.out.map Check.glider = [e2, c2] := by
  have h : run2.out = [run2.out.getD 0 (GliderKind.Ebar, 0, 0), run2.out.getD 1 (GliderKind.C2, 0, 0)] := by
    decide +kernel
  conv => lhs; rw [h]
  rfl

theorem checked2 : meetingB [c, e] run2 = true := by decide +kernel

theorem meets2 : Meeting run2.T (edgeL run2) (edgeR run2) [c, e] [e2, c2] := by
  have w := out_wide (run2.out.map Check.glider) (by rw [out2_eq]; decide +kernel) (by rw [out2_eq]; decide +kernel)
  have m := meeting_sound _ _ checked2 w.1 w.2
  rwa [out2_eq] at m

def b : Nat := (e2.t + 30 * run2.T - e.t - run2.T) % 30

def a : Nat := (c2.t + 7 * run2.T - c.t - run2.T) % 7

def Z : Int := e2.d - (advanceN (run2.T + b) e).d

def Y : Int := c2.d - c.d

def leftMost : Int := c.d + c2ColLeft - c2ColRight - 20

def rightLeast : Int := c2.d + c2ColRight - c2ColLeft + 20

def sep : Int := e2.lo - (leftMost + reachC2)

found m0 : Nat := ((List.range (run2.T + 1)).filter fun m => decide (sep ≤ Free.gap c e m)).getLast?.getD 0

theorem e_out : advanceN run2.T (moved b Z e) = e2 :=
  Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem c_out : advanceN run2.T (moved a Y c) = c2 :=
  Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

def nearB (d : Int) : Nat → PlacedGlider → PlacedGlider → Bool
  | 0, _, _ => true
  | n + 1, x, y => decide (y.lo - x.hi < d) && nearB d n x.advance y.advance

theorem near_spec (d : Int) : ∀ (n : Nat) (x y : PlacedGlider), nearB d n x y = true →
    ∀ r, r < n → Free.gap x y r < d
  | 0, _, _, _, r, hr => absurd hr (Nat.not_lt_zero r)
  | n + 1, x, y, h, r, hr => by
    simp only [nearB, Bool.and_eq_true, decide_eq_true_eq] at h
    cases r with
    | zero => exact h.1
    | succ r => exact near_spec d n x.advance y.advance h.2 r (by omega)

theorem near_shift (n : Nat) (x y : PlacedGlider) (r : Nat) :
    Free.gap (advanceN n x) (advanceN n y) r = Free.gap x y (n + r) := by
  unfold Free.gap
  rw [← advanceN_plus, ← advanceN_plus, Nat.add_comm r n]

theorem late_check : nearB sep (Free.period c e) (advanceN (m0 + 1) c) (advanceN (m0 + 1) e) = true := by
  decide +kernel

theorem late (m : Nat) (hm : m0 < m) : Free.gap c e m < sep := by
  have h := near_spec _ _ _ _ late_check ((m - (m0 + 1)) % Free.period c e) (Nat.mod_lt _ (Free.period_pos c e))
  rw [near_shift] at h
  have g := Free.gap_periods c e (m0 + 1 + (m - (m0 + 1)) % Free.period c e) ((m - (m0 + 1)) / Free.period c e)
  have s := Nat.mod_add_div (m - (m0 + 1)) (Free.period c e)
  rw [Nat.mul_comm] at s
  rw [show m0 + 1 + (m - (m0 + 1)) % Free.period c e + (m - (m0 + 1)) / Free.period c e * Free.period c e = m by
    omega] at g
  have w : Free.widening c e ≤ 0 := by decide +kernel
  have y := Int.mul_nonneg (Int.natCast_nonneg ((m - (m0 + 1)) / Free.period c e))
    (show 0 ≤ -Free.widening c e by omega)
  rw [Int.mul_neg] at y
  omega

theorem flies : FliesFor m0 [c, e] := by
  intro k hk
  have j : Free.Joined [c, e] := joined_spec _ (by decide +kernel)
  have gs : gapsB 4 (m0 + 1) c e = true := by decide +kernel
  exact Free.flight k c [e] j (fun m hm => ⟨by
    have := gaps_spec 4 _ c e gs m (by omega)
    unfold Free.gap at this
    omega, trivial⟩)

theorem clear (k : Nat) (hk : k ≤ Free.period c e) : 4 ≤ Free.gap c e k := by
  have gs : gapsB 4 (Free.period c e + 1) c e = true := by decide +kernel
  exact gaps_spec 4 _ c e gs k (by omega)

theorem behind : Behind e2 c2 := by
  intro t
  have gs : gapsB 8 (Free.period e2 c2) e2 c2 = true := by decide +kernel
  have := Free.gap_widening 8 e2 c2 (by decide +kernel) (fun r hr => gaps_spec 8 _ e2 c2 gs r hr) t
  unfold Free.gap at this
  omega

theorem len : run2.edges.length = run2.T + 1 := by decide +kernel

theorem left_check : run2.edges.all (fun x => decide (leftMost + reachC2 + 2 ≤ x.1)) = true := by decide +kernel

theorem left (g : PlacedGlider) (hg : g.kind = .C2) (ap : C2Apart g c) (t : Nat) (ht : t ≤ run2.T) :
    (advanceN t g).hi + 2 ≤ edgeL run2 t := by
  obtain ⟨-, o, ho, o10, -⟩ := ap
  have ck : c.kind = .C2 := by decide +kernel
  have r := Meeting.over_read g c _ _ o (cols_C2 g hg) (cols_C2 c ck) ho
  have hl : t < run2.edges.length := by rw [len]; omega
  have z := of_decide_eq_true (List.all_eq_true.mp left_check _ (List.getElem_mem hl))
  have eq : edgeL run2 t = (run2.edges[t]).1 := by unfold edgeL; rw [List.getElem?_eq_getElem hl]; rfl
  have := c2_hi g hg t
  unfold leftMost at z
  simp only at r
  omega

theorem room (g : PlacedGlider) (hg : g.kind = .C2) (ap : C2Apart g c) :
    (advanceN run2.T g).hi + sep ≤ (advanceN run2.T (moved b Z e)).lo := by
  obtain ⟨-, o, ho, o10, -⟩ := ap
  have ck : c.kind = .C2 := by decide +kernel
  have r := Meeting.over_read g c _ _ o (cols_C2 g hg) (cols_C2 c ck) ho
  have := c2_hi g hg run2.T
  rw [e_out]
  unfold sep leftMost
  simp only at r
  omega

def sufMax : List Int → List Int
  | [] => []
  | x :: xs =>
    match sufMax xs with
    | [] => [x]
    | y :: ys => max x y :: y :: ys

theorem sufMax_length : ∀ l : List Int, (sufMax l).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := sufMax_length xs
    unfold sufMax
    split
    · rename_i e
      rw [e] at ih
      simp only [List.length_nil, List.length_cons] at ih ⊢
      omega
    · rename_i y ys e
      rw [e] at ih
      simp only [List.length_cons] at ih ⊢
      omega

theorem sufMax_spec : ∀ (l : List Int) (m t : Nat) (x y : Int), (sufMax l)[m]? = some y → l[t]? = some x → m ≤ t → x ≤ y
  | [], m, t, x, y, h, _, _ => by simp [sufMax] at h
  | z :: l, m, t, x, y, h, hx, hmt => by
    have ih := sufMax_spec l
    cases l with
    | nil =>
      cases m with
      | zero =>
        cases t with
        | zero =>
          have e1 : z = y := Option.some.inj h
          have e2 : z = x := Option.some.inj hx
          omega
        | succ t => simp at hx
      | succ m => simp [sufMax] at h
    | cons w l =>
      have ne : ∃ v vs, sufMax (w :: l) = v :: vs := by
        cases hs : sufMax l with
        | nil => exact ⟨w, [], by simp [sufMax, hs]⟩
        | cons v vs => exact ⟨max w v, v :: vs, by simp [sufMax, hs]⟩
      obtain ⟨v, vs, hv⟩ := ne
      have e : sufMax (z :: w :: l) = max z v :: v :: vs := by
        rw [sufMax, hv]
      rw [e] at h
      cases m with
      | zero =>
        have e1 : max z v = y := Option.some.inj h
        cases t with
        | zero =>
          have e2 : z = x := Option.some.inj hx
          omega
        | succ t =>
          have := ih 0 t x v (by rw [hv]; rfl) (by simpa using hx) (Nat.zero_le _)
          omega
      | succ m =>
        cases t with
        | zero => omega
        | succ t => exact ih m t x y (by rw [hv]; simpa using h) (by simpa using hx) (by omega)

def shifted (p : Nat) : Nat → List Int → List Int
  | _, [] => []
  | i, x :: xs => (x + 2 - loC2 ((p + i) % 7)) :: shifted p (i + 1) xs

theorem shifted_get (p : Nat) : ∀ (l : List Int) (i t : Nat) (x : Int), l[t]? = some x →
    (shifted p i l)[t]? = some (x + 2 - loC2 ((p + (i + t)) % 7))
  | [], _, _, _, h => by simp at h
  | y :: l, i, 0, x, h => by
    have : y = x := Option.some.inj h
    subst this; rfl
  | y :: l, i, t + 1, x, h => by
    have := shifted_get p l (i + 1) t x (by simpa using h)
    rw [show i + 1 + t = i + (t + 1) by omega] at this
    simpa [shifted] using this

def rightGo (p : Nat) (D : Int) : Nat → Nat → PlacedGlider → List Int → Bool
  | 0, _, _, _ => true
  | n + 1, m, y, s :: ss => (!decide (y.hi + 8 ≤ D + loC2 ((p + m) % 7)) || decide (s ≤ D)) && rightGo p D n (m + 1) y.advance ss
  | _ + 1, _, _, [] => false

theorem rightGo_spec (p : Nat) (D : Int) : ∀ (n m0 : Nat) (y : PlacedGlider) (ss : List Int), rightGo p D n m0 y ss = true →
    ∀ m, m < n → ∃ s, ss[m]? = some s ∧ ((advanceN m y).hi + 8 ≤ D + loC2 ((p + (m0 + m)) % 7) → s ≤ D)
  | 0, _, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | n + 1, _, y, [], h, _, _ => by simp [rightGo] at h
  | n + 1, m0, y, s :: ss, h, m, hm => by
    simp only [rightGo, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h
    cases m with
    | zero =>
      refine ⟨s, rfl, fun f => ?_⟩
      rcases h.1 with x | x
      · exact absurd f x
      · exact x
    | succ m =>
      obtain ⟨v, e, k⟩ := rightGo_spec p D n (m0 + 1) y.advance ss h.2 m (by omega)
      rw [show m0 + 1 + m = m0 + (m + 1) by omega] at k
      exact ⟨v, by simpa using e, k⟩

def sufs (p : Nat) : List Int := sufMax (shifted p 0 (run2.edges.map Prod.snd))

theorem right_near : (List.range 8).all (fun k => (List.range 7).all fun p =>
    !joinedB [moved a Y c, Check.glider (GliderKind.C2, p, rightLeast + 8 * (k : Int))] ||
      rightGo p (rightLeast + 8 * (k : Int)) (m0 + 1) 0 e (sufs p)) = true := by decide +kernel

theorem right_far : (List.range 7).all (fun p => (sufs p).all fun s => decide (s ≤ rightLeast + 64)) = true := by
  decide +kernel

theorem right (g : PlacedGlider) (hg : g.kind = .C2) (ap : C2Apart (moved a Y c) g) (m : Nat) (hm : m ≤ m0)
    (far : (advanceN m e).hi + 8 ≤ (advanceN m g).lo) (t : Nat) (hmt : m ≤ t) (ht : t ≤ run2.T) :
    edgeR run2 t + 2 ≤ (advanceN t g).lo := by
  obtain ⟨j, o, ho, o10, o4⟩ := ap
  have mk : (moved a Y c).kind = .C2 := (kind_moved _ _ _).trans (by decide +kernel)
  have md : (moved a Y c).d = c2.d := by rw [← c_out]; exact (c2_d _ mk _).symm
  have gd : ∃ k : Nat, g.d = rightLeast + 8 * (k : Int) := by
    refine ⟨((o - 10) / 4).toNat, ?_⟩
    rw [over_cols _ _ _ _ (cols_C2 _ mk) (cols_C2 g hg)] at ho
    split at ho
    · have := Option.some.inj ho
      unfold overOf at this
      unfold rightLeast
      simp only at this
      omega
    · cases ho
  obtain ⟨k, gd⟩ := gd
  have hl : t < run2.edges.length := by rw [len]; omega
  have T : GliderKind.C2.returns.T = 7 := by decide +kernel
  have gt : g.t < 7 := by have h := g.ht; rw [hg, T] at h; exact h
  have l1 := c2_lo g hg m
  have l2 := c2_lo g hg t
  have eq : edgeR run2 t = (run2.edges[t]).2 := by unfold edgeR; rw [List.getElem?_eq_getElem hl]; rfl
  have get := shifted_get g.t (run2.edges.map Prod.snd) 0 t (run2.edges[t]).2
    (by rw [List.getElem?_map, List.getElem?_eq_getElem hl]; rfl)
  rw [Nat.zero_add] at get
  by_cases big : 8 ≤ k
  · have mem := List.mem_of_getElem? get
    have F := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp right_far g.t (List.mem_range.mpr gt)) _
      (show (sufMax (shifted g.t 0 (run2.edges.map Prod.snd)))[t]?.getD 0 ∈ sufs g.t from by
        have : t < (sufMax (shifted g.t 0 (run2.edges.map Prod.snd))).length := by
          rw [sufMax_length]; exact (List.getElem?_eq_some_iff.mp get).1
        rw [List.getElem?_eq_getElem this]
        exact List.getElem_mem this))
    have lt : t < (sufMax (shifted g.t 0 (run2.edges.map Prod.snd))).length := by
      rw [sufMax_length]; exact (List.getElem?_eq_some_iff.mp get).1
    have le := sufMax_spec _ t t _ _ (List.getElem?_eq_getElem lt) get (Nat.le_refl _)
    rw [List.getElem?_eq_getElem lt] at F
    simp only [Option.getD_some] at F
    omega
  have same : g = Check.glider (GliderKind.C2, g.t, rightLeast + 8 * (k : Int)) := by
    refine Meeting.glider_ext _ _ hg ?_ gd
    show g.t = g.t % GliderKind.C2.returns.T
    rw [T, Nat.mod_eq_of_lt gt]
  have J := List.all_eq_true.mp (List.all_eq_true.mp right_near k (List.mem_range.mpr (by omega))) g.t
    (List.mem_range.mpr gt)
  rw [← same] at J
  have jb : joinedB [moved a Y c, g] = true := by
    simp only [joinedB, Bool.and_true, beq_iff_eq]
    exact j.1
  rw [jb] at J
  simp only [Bool.not_true, Bool.false_or] at J
  obtain ⟨s, es, K⟩ := rightGo_spec _ _ _ _ _ _ J m (by omega)
  rw [Nat.zero_add] at K
  have le := sufMax_spec _ m t _ s es get hmt
  have := K (by omega)
  omega

def minLo : Int := (List.range 7).foldl (fun m t => min m (loC2 t)) 0

theorem lo_min : ∀ p : Fin 7, minLo ≤ loC2 p.val := by decide +kernel

theorem wide_check : run2.edges.all (fun x => decide (x.1 + 9 ≤ x.2)) = true := by decide +kernel

theorem wide (t : Nat) (ht : t ≤ run2.T) : edgeL run2 t + 9 ≤ edgeR run2 t := by
  have hl : t < run2.edges.length := by rw [len]; omega
  have z := of_decide_eq_true (List.all_eq_true.mp wide_check _ (List.getElem_mem hl))
  unfold edgeL edgeR
  rw [List.getElem?_eq_getElem hl]
  exact z

def quietGo (f : Check.Frame) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, t, w => bitsAgree (Check.matchF f.N w) 0 t (f.N - t - 13) && quietGo f n (t + 1) (bitStep f.N w)

theorem quietGo_spec (f : Check.Frame) : ∀ (n t w : Nat), quietGo f n t w = true → ∀ k, k < n →
    bitsAgree (Check.matchF f.N (bitRun f.N k w)) 0 (t + k) (f.N - (t + k) - 13) = true
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, t, w, h, k, hk => by
    simp only [quietGo, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      have := quietGo_spec f n (t + 1) (bitStep f.N w) h.2 k (by omega)
      rw [bitRun_succ'] at this
      rwa [show t + (k + 1) = t + 1 + k by omega]

def quietRunB (gs : List PlacedGlider) (T : Nat) : Bool :=
  let f := Check.frame gs T
  !gs.isEmpty && (gs.map Crossing.piece).all (fun p => decide (f.L ≤ p.1)) &&
    (gs.map Crossing.piece).all (fun p => decide (p.1 + p.2.2.1 ≤ f.R)) && decide (f.L ≤ f.R) &&
    quietGo f (T + 1) 0 (Check.start gs f)

theorem quietRun_spec (gs : List PlacedGlider) (T : Nat) (h : quietRunB gs T = true) (t : Nat) (ht : t ≤ T) :
    Quiet.Quiet (evolve t (rowOf gs)) := by
  unfold quietRunB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ni, hL⟩, hR⟩, hLR⟩, run⟩ := h
  have ni' : gs ≠ [] := by intro e; rw [e] at ni; simp at ni
  generalize hf0 : Check.frame gs T = f at hL hR hLR run
  have fP : f.P = leftEther gs := by rw [← hf0]; rfl
  have fQ : f.Q = rightEther gs := by rw [← hf0]; exact Check.rightEther_eq gs _ ni'
  have fa : f.a = f.L - 2 * T - Check.margin := by rw [← hf0]; rfl
  have fN : f.N = (f.R - f.L).toNat + 4 * T + 2 * Check.margin := by rw [← hf0]; rfl
  have m30 : Check.margin = 30 := rfl
  have row0 : rowOf gs = placeRow f.P (gs.map Crossing.piece) := by rw [fP]; exact Check.rowOf_eq gs ni'
  have w0 : Check.start gs f = bitsOf (rowOf gs) f.a f.N := by rw [row0, bitsOf_placeRow]; rfl
  have left : ∀ (t : Nat) (i : Int), i < f.L - t → evolve t (rowOf gs) i = etherRow (i + f.P + 4 * t) := by
    intro t i hi
    have h0 : ∀ j, j < f.L → rowOf gs j = etherAt f.P j := by
      intro j hj; rw [row0, placeRow_left _ _ f.L j hL hj]; rfl
    rw [evolve_agree_left h0 t i hi, evolve_etherAt]
  have right : ∀ (t : Nat) (i : Int), f.R + t ≤ i → evolve t (rowOf gs) i = etherRow (i + f.Q + 4 * t) := by
    intro t i hi
    have h0 : ∀ j, f.R ≤ j → rowOf gs j = etherAt f.Q j := by
      intro j hj
      rw [row0, placeRow_right _ _ f.R j hR hj, Check.rightEther_eq gs _ ni', fQ]; rfl
    rw [evolve_agree_right h0 t i hi, evolve_etherAt]
  have cells : ∀ t k : Nat, t ≤ k → k < f.N - t →
      (bitRun f.N t (Check.start gs f)).testBit k = evolve t (rowOf gs) (f.a + k) := by
    intro t k h1 h2
    have := bitRun_sound (Nat.le_refl _) (holds_bitsOf (rowOf gs) f.a f.N) t k (by omega) h2
    rw [w0]; exact this.symm
  intro j
  by_cases c : j + 13 < f.L - t
  · exact Check.ether_quiet_at _ j (f.P + 4 * t) (fun k hk => by rw [left t _ (by omega)]; congr 1; omega)
  by_cases c2 : f.R + t ≤ j
  · exact Check.ether_quiet_at _ j (f.Q + 4 * t) (fun k hk => by rw [right t _ (by omega)]; congr 1; omega)
  intro hs
  have len14 : spatialF.length = 14 := by decide
  have q := quietGo_spec f _ 0 _ run t (by omega)
  rw [Nat.zero_add] at q
  have bad : (Check.matchF f.N (bitRun f.N t (Check.start gs f))).testBit (j - f.a).toNat = true := by
    apply Check.matchF_testBit _ _ _ (by omega)
    intro p hp
    obtain ⟨-, lt, ep⟩ := List.mem_zipIdx hp
    simp only [Nat.zero_add, Nat.sub_zero] at lt ep
    rw [cells t _ (by omega) (by omega),
      show f.a + (((j - f.a).toNat + p.2 : Nat) : Int) = j + (p.2 : Int) by omega, ep]
    have := congrArg (fun l => l[p.2]?) hs
    simp only [spatial, List.getElem?_map, List.getElem?_range lt] at this
    rw [List.getElem?_eq_getElem lt] at this
    exact Option.some.inj this
  have z := bitsAgree_testBit q (j - f.a).toNat (by omega) (by omega)
  rw [bad, Nat.zero_testBit] at z
  exact Bool.noConfusion z

theorem flown (a : PlacedGlider) (rest : List PlacedGlider) (n T : Nat) (j : Free.Joined (a :: rest))
    (ap : ∀ k, k ≤ n → Free.Apart 4 ((a :: rest).map (advanceN k)))
    (q : ∀ s, s ≤ T → Quiet.Quiet (evolve s (rowOf (a :: rest)))) (t : Nat) (ht : t + n ≤ T) :
    Quiet.Quiet (evolve t (rowOf ((a :: rest).map (advanceN n)))) := by
  have f : evolve n (rowOf (a :: rest)) = rowOf ((a :: rest).map (advanceN n)) := Free.flight n a rest j ap
  rw [← f, ← evolve_add]
  exact q _ ht

def c3 (p : Nat) (D : Int) : PlacedGlider := Check.glider (GliderKind.C2, p, D)

def leftNearB (k p : Nat) : Bool :=
  let g := c3 p (leftMost - 8 * (k : Int))
  !joinedB [g, c] || (joinedB [g, c, e] && gapsB 4 (m0 + 1) g c && quietRunB [g, c, e] run2.T)

theorem left_near : (List.range 2).all (fun k => (List.range 7).all fun p => leftNearB k p) = true := by
  decide +kernel

theorem left_far : run2.edges.all (fun x => decide (leftMost - 16 + reachC2 + 13 ≤ x.1)) = true := by decide +kernel

theorem gapsB_apart (n : Nat) (x y : PlacedGlider) (h : gapsB 4 n x y = true) (k : Nat) (hk : k < n) :
    (advanceN k x).hi + 4 ≤ (advanceN k y).lo := by
  have := gaps_spec 4 n x y h k hk
  unfold Free.gap at this
  omega

theorem quietLeft (g : PlacedGlider) (hg : g.kind = .C2) (ap : C2Apart g c) (m : Nat) (hm : m ≤ m0) (t : Nat)
    (ht : t ≤ run2.T - m) (j : Int) :
    spatial (evolve t (rowOf ([g, c, e].map (advanceN m)))) j spatialF.length ≠ spatialF := by
  have apc := ap
  obtain ⟨jg, o, ho, o10, o4⟩ := ap
  have ck : c.kind = .C2 := by decide +kernel
  have gd : ∃ k : Nat, g.d = leftMost - 8 * (k : Int) := by
    refine ⟨((o - 10) / 4).toNat, ?_⟩
    rw [over_cols _ _ _ _ (cols_C2 g hg) (cols_C2 _ ck)] at ho
    split at ho
    · have := Option.some.inj ho
      unfold overOf at this
      unfold leftMost
      simp only at this
      omega
    · cases ho
  obtain ⟨k, gd⟩ := gd
  have mT : m ≤ run2.T := Nat.le_trans hm (by decide +kernel)
  have jce : Free.Joined [c, e] := joined_spec _ (by decide +kernel)
  have gce : Free.Joined [g, c, e] := ⟨jg.1, jce⟩
  have cg : gapsB 4 (m0 + 1) c e = true := by decide +kernel
  have T7 : GliderKind.C2.returns.T = 7 := by decide +kernel
  have gt : g.t < 7 := by have h := g.ht; rw [hg, T7] at h; exact h
  by_cases big : 2 ≤ k
  · have h := Meeting.span meets2
    have base : Quiet.Quiet (evolve (t + m) (rowOf [g, c, e])) := by
      have tm : t + m ≤ run2.T := by omega
      have gl : ∀ s, s ≤ run2.T → (advanceN s g).hi + 2 ≤ edgeL run2 s := fun s hs => left g hg apc s hs
      have h1 : g.hi ≤ c.lo := by
        have := c2_room g c hg ck o ho o10
        omega
      have F := (frame h [g] [] ⟨jg.1, jce⟩ ⟨by omega, apart_spec [c, e] (by decide +kernel)⟩
        (Quiet.flies_one g) trivial (fun _ _ => trivial) trivial
        (fun s hs w ew => by
          have : g = w := Option.some.inj ew
          subst this
          exact gl s hs)
        (fun _ _ _ eb => by cases eb)).2.2.2 (t + m) tm
      have far : (advanceN (t + m) g).hi + 13 ≤ edgeL run2 (t + m) := by
        have hl : t + m < run2.edges.length := by rw [len]; omega
        have z := of_decide_eq_true (List.all_eq_true.mp left_far _ (List.getElem_mem hl))
        have eq : edgeL run2 (t + m) = (run2.edges[t + m]).1 := by
          unfold edgeL; rw [List.getElem?_eq_getElem hl]; rfl
        have := c2_hi g hg (t + m)
        omega
      refine Quiet.quiet_glue _ (rowOf [advanceN (t + m) g]) (evolve (t + m) (rowOf [c, e]))
        (advanceN (t + m) g).hi (edgeL run2 (t + m)) far (fun i hi => ?_) (fun i hi => ?_)
        (Quiet.one_quiet _ (Or.inl ((advanceN_spec _ g).1.trans hg))) (h.quiet _ tm)
      · exact (F i).1 g rfl hi
      · exact (F i).2.1 (fun w ew => by
          have : g = w := Option.some.inj ew
          subst this
          exact hi) (fun _ eb => by cases eb)
    have gcgap : gapsB 4 (m0 + 1) g c = true ∨ True := Or.inr trivial
    have fl : evolve m (rowOf [g, c, e]) = rowOf ([g, c, e].map (advanceN m)) := by
      refine Free.flight m g [c, e] gce (fun s hs => ⟨?_, gapsB_apart _ _ _ cg s (by omega), trivial⟩)
      have e1 := c2apart_moved g c hg ck s 0 apc
      rw [moved_zero, moved_zero] at e1
      obtain ⟨_, o', ho', h10, _⟩ := e1
      exact c2_room _ _ ((advanceN_spec s g).1.trans hg) ((advanceN_spec s c).1.trans ck) o' ho' h10 |>
        (fun x => by omega)
    rw [← fl, ← evolve_add]
    exact base j
  · have same : g = c3 g.t (leftMost - 8 * (k : Int)) := by
      refine Meeting.glider_ext _ _ hg ?_ gd
      show g.t = g.t % GliderKind.C2.returns.T
      rw [T7, Nat.mod_eq_of_lt gt]
    have J := List.all_eq_true.mp (List.all_eq_true.mp left_near k (List.mem_range.mpr (by omega))) g.t
      (List.mem_range.mpr gt)
    unfold leftNearB at J
    dsimp only at J
    rw [← same] at J
    have jb : joinedB [g, c] = true := by
      simp only [joinedB, Bool.and_true, beq_iff_eq]
      exact jg.1
    rw [jb] at J
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at J
    obtain ⟨⟨_, gg⟩, qr⟩ := J
    exact flown g [c, e] m run2.T gce
      (fun s hs => ⟨gapsB_apart _ _ _ gg s (by omega), gapsB_apart _ _ _ cg s (by omega), trivial⟩)
      (quietRun_spec _ _ qr) t (by omega) j

def farAt (g : PlacedGlider) (m : Nat) : Bool := decide ((advanceN m e).hi + 8 ≤ (advanceN m g).lo)

def rightNearB (k p : Nat) : Bool :=
  let g := c3 p (rightLeast + 8 * (k : Int))
  !joinedB [moved a Y c, g] ||
    match (List.range (m0 + 1)).find? (farAt g) with
    | none => true
    | some m1 => joinedB [c, e, g] && (List.range (m0 + 1 - m1)).all (fun s => decide
          ((advanceN (m1 + s) e).hi + 4 ≤ (advanceN (m1 + s) g).lo)) &&
        quietRunB ([c, e, g].map (advanceN m1)) (run2.T - m1)

theorem right_runs : (List.range 8).all (fun k => (List.range 7).all fun p => rightNearB k p) = true := by
  decide +kernel

theorem right_wide : run2.edges.all (fun x => decide (x.2 + 13 ≤ rightLeast + 64 + minLo)) = true := by
  decide +kernel

theorem quietRight (g : PlacedGlider) (hg : g.kind = .C2) (ap : C2Apart (moved a Y c) g) (m : Nat) (hm : m ≤ m0)
    (far : (advanceN m e).hi + 8 ≤ (advanceN m g).lo) (t : Nat) (ht : t ≤ run2.T - m) (j : Int) :
    spatial (evolve t (rowOf ([c, e, g].map (advanceN m)))) j spatialF.length ≠ spatialF := by
  have apc := ap
  obtain ⟨jg, o, ho, o10, o4⟩ := ap
  have mk : (moved a Y c).kind = .C2 := (kind_moved _ _ _).trans (by decide +kernel)
  have ck : c.kind = .C2 := by decide +kernel
  have gd : ∃ k : Nat, g.d = rightLeast + 8 * (k : Int) := by
    refine ⟨((o - 10) / 4).toNat, ?_⟩
    rw [over_cols _ _ _ _ (cols_C2 _ mk) (cols_C2 g hg)] at ho
    have md : (moved a Y c).d = c2.d := by rw [← c_out]; exact (c2_d _ mk _).symm
    split at ho
    · have := Option.some.inj ho
      unfold overOf at this
      unfold rightLeast
      simp only at this
      omega
    · cases ho
  obtain ⟨k, gd⟩ := gd
  have mT : m ≤ run2.T := Nat.le_trans hm (by decide +kernel)
  have jce : Free.Joined [c, e] := joined_spec _ (by decide +kernel)
  have cg : gapsB 4 (m0 + 1) c e = true := by decide +kernel
  have T7 : GliderKind.C2.returns.T = 7 := by decide +kernel
  have gt : g.t < 7 := by have h := g.ht; rw [hg, T7] at h; exact h
  by_cases big : 8 ≤ k
  · have jm := joined_advance m _ jce
    have om : Free.Apart 0 ([c, e].map (advanceN m)) :=
      ⟨by have := gapsB_apart _ _ _ cg m (by omega); omega, trivial⟩
    have rep : FliesFor m [c, e] := fun s hs => flies s (by omega)
    obtain ⟨eL', eR', M, E⟩ := transport0 meets2 [advanceN m c, advanceN m e] m 0 jm om rep mT
      (by simp [slide_zero])
    have farR : ∀ s, s ≤ run2.T - m → edgeR run2 (m + s) + 13 ≤ (advanceN (m + s) g).lo := by
      intro s hs
      have hl : m + s < run2.edges.length := by rw [len]; omega
      have z := of_decide_eq_true (List.all_eq_true.mp right_wide _ (List.getElem_mem hl))
      have eq : edgeR run2 (m + s) = (run2.edges[m + s]).2 := by
        unfold edgeR; rw [List.getElem?_eq_getElem hl]; rfl
      have := c2_lo g hg (m + s)
      have := lo_min ⟨(g.t + (m + s)) % 7, by omega⟩
      simp only at this
      omega
    have kgm : (advanceN m g).kind = .C2 := (advanceN_spec m g).1.trans hg
    have eg : ∀ s, advanceN s (advanceN m g) = advanceN (m + s) g := fun s => by rw [Nat.add_comm m s]; exact (advanceN_plus s m g).symm
    have egm : (advanceN m e).hi ≤ (advanceN m g).lo := by omega
    have er : (e.rightPhase - (moved a Y c).rightPhase) % 14 = 0 := by decide +kernel
    have jceg : Free.Joined [c, e, g] := ⟨jce.1, by have := jg.1; omega, trivial⟩
    have jj : Free.Joined ([advanceN m c, advanceN m e] ++ [advanceN m g]) := joined_advance m _ jceg
    have F := (frame (Meeting.span M) [] [advanceN m g] jj
      ⟨om.1, by omega, trivial⟩ trivial (Quiet.flies_one _) (fun _ _ => trivial) trivial (fun _ _ _ ea => by cases ea)
      (fun s hs w ew => by
        have : advanceN m g = w := Option.some.inj ew
        subst this
        rw [(E s hs).2, eg]
        have := farR s hs
        omega)).2.2.2 t ht
    have qg := Quiet.one_quiet (advanceN t (advanceN m g)) (Or.inl ((advanceN_spec _ _).1.trans kgm))
    refine Quiet.quiet_glue _ (evolve t (rowOf [advanceN m c, advanceN m e])) (rowOf [advanceN t (advanceN m g)])
      (eR' t) (advanceN t (advanceN m g)).lo (by rw [(E t ht).2, eg]; have := farR t ht; omega)
      (fun i hi => ?_) (fun i hi => ?_) (M.quiet t ht) qg j
    · exact (F i).2.1 (fun _ ea => by cases ea) (fun w ew => by
        have : advanceN m g = w := Option.some.inj ew
        subst this
        exact hi)
    · exact (F i).2.2 _ rfl hi
  · have same : g = c3 g.t (rightLeast + 8 * (k : Int)) := by
      refine Meeting.glider_ext _ _ hg ?_ gd
      show g.t = g.t % GliderKind.C2.returns.T
      rw [T7, Nat.mod_eq_of_lt gt]
    have J := List.all_eq_true.mp (List.all_eq_true.mp right_runs k (List.mem_range.mpr (by omega))) g.t
      (List.mem_range.mpr gt)
    unfold rightNearB at J
    dsimp only at J
    rw [← same] at J
    have jb : joinedB [moved a Y c, g] = true := by
      simp only [joinedB, Bool.and_true, beq_iff_eq]
      exact jg.1
    rw [jb] at J
    simp only [Bool.not_true, Bool.false_or] at J
    have fm : farAt g m = true := decide_eq_true far
    split at J
    · rename_i hnone
      have := List.find?_eq_none.mp hnone m (List.mem_range.mpr (by omega))
      exact absurd fm this
    · rename_i m1 hfound
      simp only [Bool.and_eq_true] at J
      obtain ⟨⟨jceg, gaps⟩, qr⟩ := J
      have le : m1 ≤ m := by
        rcases Nat.lt_or_ge m m1 with h | h
        · have := (List.find?_range_eq_some.mp hfound).2.2 m h
          rw [fm] at this
          exact absurd this (by decide)
        · exact h
      have J3 := joined_advance m1 _ (joined_spec _ jceg)
      have step : ∀ s, (advanceN s (advanceN m1 c)) = advanceN (m1 + s) c ∧
          advanceN s (advanceN m1 e) = advanceN (m1 + s) e ∧ advanceN s (advanceN m1 g) = advanceN (m1 + s) g :=
        fun s => by
          rw [Nat.add_comm m1 s]
          exact ⟨(advanceN_plus s m1 c).symm, (advanceN_plus s m1 e).symm, (advanceN_plus s m1 g).symm⟩
      have res := flown (advanceN m1 c) [advanceN m1 e, advanceN m1 g] (m - m1) (run2.T - m1) J3
        (fun s hs => by
          show (advanceN s (advanceN m1 c)).hi + 4 ≤ (advanceN s (advanceN m1 e)).lo ∧
            (advanceN s (advanceN m1 e)).hi + 4 ≤ (advanceN s (advanceN m1 g)).lo ∧ True
          rw [(step s).1, (step s).2.1, (step s).2.2]
          refine ⟨gapsB_apart _ _ _ cg _ (by omega), ?_, trivial⟩
          exact of_decide_eq_true (List.all_eq_true.mp gaps s (List.mem_range.mpr (by omega))))
        (quietRun_spec _ _ qr) t (by omega)
      have shape : [advanceN m1 c, advanceN m1 e, advanceN m1 g].map (advanceN (m - m1)) =
          [c, e, g].map (advanceN m) := by
        simp only [List.map_cons, List.map_nil, (step _).1, (step _).2.1, (step _).2.2,
          show m1 + (m - m1) = m by omega]
      rw [shape] at res
      exact res j

end TileC2

namespace TileC2

open Check Free Passes CrossC2

theorem tile : C2Tile c e run2.T (edgeL run2) (edgeR run2) a Y b Z sep m0 :=
  { ck := by decide +kernel, ek := by decide +kernel, over := over_of _ _ _ (by decide +kernel),
    clear := clear, flies := flies, late := late, short := by decide +kernel,
    meet := by rw [e_out, c_out]; exact meets2,
    outE := overAt_of _ _ _ _ (by decide +kernel), newC := overAt_of _ _ _ _ (by decide +kernel),
    left := left, right := right, room := room, behind := by rw [e_out, c_out]; exact behind,
    quietLeft := quietLeft, quietRight := quietRight, wide := wide }

end TileC2

open TileC2 in
theorem c2_tile : ∃ a Y b Z d m0, Passes.C2Tile CrossC2.c CrossC2.e TileC2.run2.T (Check.edgeL TileC2.run2)
    (Check.edgeR TileC2.run2) a Y b Z d m0 :=
  ⟨_, _, _, _, _, _, tile⟩

open Passes TileC2 in
theorem ebar_passes_C2 (cs : List PlacedGlider) (e : PlacedGlider) (s : Spaced cs) (ke : e.kind = .Ebar)
    (j : Free.Joined (cs ++ [e])) (ap : Free.Apart 0 (cs ++ [e]))
    (near : ∀ x, cs.getLast? = some x → Over x e 3 ∧ x.hi + sep ≤ e.lo) :
    ∃ S eL eR, Meeting S eL eR (cs ++ [e]) ((crossed TileC2.b Z cs.length e :: cs.map (moved TileC2.a Y)).map (advanceN S)) ∧
      ∀ x, cs.getLast? = some x → OverAt e (moved TileC2.a Y x) true 0 :=
  ebar_passes tile cs e s ke j ap near

end Rule110
