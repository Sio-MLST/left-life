import Rule110.Run.Passes
import Rule110.Run.Clauses
import Rule110.Run.Quiet
import Rule110.Clusters.Flight

namespace Rule110

namespace Margins

open Free Clauses Check

theorem partsFly_tail (a : Part) (l : List Part) (h : PartsFly (a :: l)) : PartsFly l := by
  cases l with
  | nil => trivial
  | cons b l => exact h.2

theorem partsSep_tail (a : Part) (l : List Part) (h : PartsSep (a :: l)) : PartsSep l := by
  match l, h with
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => exact h.2

theorem partsFly_drop : ∀ (n : Nat) (l : List Part), PartsFly l → PartsFly (l.drop n)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | n + 1, a :: l, h => partsFly_drop n l (partsFly_tail a l h)

theorem partsSep_drop : ∀ (n : Nat) (l : List Part), PartsSep l → PartsSep (l.drop n)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | n + 1, a :: l, h => partsSep_drop n l (partsSep_tail a l h)

theorem cluster_drop_flies (bs : List Block) (h : ∀ b ∈ bs, BlockDesign.ChainBlock b) (n : Nat) :
    Free.Flies ((cluster bs).drop n) := by
  have e : (cluster bs).drop n = (((blockDesign.chain bs).drop 1).drop n).map Part.toPlaced := by
    unfold cluster
    rw [List.map_drop, List.drop_one]
  rw [e]
  exact flies_of_parts _ (partsFly_drop _ _ (partsFly_drop _ _ (block_chain_flies bs h)))
    (partsSep_drop _ _ (partsSep_drop _ _ (block_chain_sep bs h)))

theorem cluster_joined (bs : List Block) (h : ∀ b ∈ bs, BlockDesign.ChainBlock b) : Free.Joined (cluster bs) := by
  have e : cluster bs = ((blockDesign.chain bs).drop 1).map Part.toPlaced := by
    unfold cluster
    rw [List.drop_one]
  rw [e]
  exact joined_of_partsFly _ (partsFly_drop _ _ (block_chain_flies bs h))

theorem place_zero (g : PlacedGlider) : place 0 0 g = g :=
  Meeting.glider_ext _ _ rfl rfl (show g.d + 0 = g.d by omega)

theorem placed_zero (l : List PlacedGlider) : placed 0 0 l = l := by
  unfold placed
  rw [show place 0 0 = id from funext place_zero, List.map_id]

theorem same_refl (l : List PlacedGlider) : Same l l := by
  refine ⟨0, 0, 0, ?_⟩
  have z : Meeting.slide 0 = id :=
    funext fun g => Meeting.glider_ext _ _ rfl rfl (show g.d + 0 = g.d by omega)
  rw [z, List.map_id]

theorem ebar_period (g : PlacedGlider) (h : g.kind = .Ebar) (t : Nat) :
    advanceN t g = Meeting.slide (-8 * ((t / 30 : Nat) : Int)) (advanceN (t % 30) g) := by
  have T : GliderKind.Ebar.returns.T = 30 := by decide +kernel
  have D : GliderKind.Ebar.returns.d = -8 := by decide +kernel
  have gt := g.ht
  rw [h, T] at gt
  have back : advanceN (30 * (t / 30)) g = Meeting.slide (-8 * ((t / 30 : Nat) : Int)) g := by
    have s := advanceN_spec (30 * (t / 30)) g
    rw [h, T, D] at s
    refine Meeting.glider_ext _ _ (s.1.trans h.symm) ?_ ?_
    · rw [s.2.1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt gt]
      rfl
    · rw [s.2.2, Nat.add_mul_div_left _ _ (by omega : 0 < 30), Nat.div_eq_of_lt gt, Nat.zero_add]
      rfl
  have split : advanceN t g = advanceN (t % 30) (advanceN (30 * (t / 30)) g) := by
    rw [← advanceN_plus, Nat.mod_add_div]
  rw [split, back, advanceN_slide]

def driftB : Bool :=
  (List.finRange GliderKind.Ebar.returns.T).all fun s => (List.range 30).all fun r =>
    decide ((advanceN r (Quiet.base .Ebar s)).hi ≤ (Quiet.base .Ebar s).hi + 16)

theorem drift_ok : driftB = true := by decide +kernel

theorem ebar_hi (g : PlacedGlider) (h : g.kind = .Ebar) (t : Nat) :
    (advanceN t g).hi ≤ g.hi + 16 - 8 * ((t / 30 : Nat) : Int) := by
  obtain ⟨s, e⟩ := Quiet.eq_base g _ h
  have r : (advanceN (t % 30) (Quiet.base .Ebar s)).hi ≤ (Quiet.base .Ebar s).hi + 16 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp drift_ok s (List.mem_finRange s)) (t % 30)
      (List.mem_range.mpr (by omega)))
  have a : (advanceN (t % 30) g).hi = (advanceN (t % 30) (Quiet.base .Ebar s)).hi + g.d := by
    have x : advanceN (t % 30) g = Meeting.slide g.d (advanceN (t % 30) (Quiet.base .Ebar s)) := by
      rw [← advanceN_slide, ← e]
    rw [x]
    exact moveBy_hi _ _
  have b : g.hi = (Quiet.base .Ebar s).hi + g.d := by
    have x : (Meeting.slide g.d (Quiet.base .Ebar s)).hi = (Quiet.base .Ebar s).hi + g.d := moveBy_hi _ _
    rwa [← e] at x
  have c : (advanceN t g).hi = (advanceN (t % 30) g).hi + -8 * ((t / 30 : Nat) : Int) := by
    rw [ebar_period g h t]
    exact moveBy_hi _ _
  omega

theorem leftFree_of_margin {T : Nat} {eL eR : Nat → Int} {a : PlacedGlider} {l out : List PlacedGlider}
    (h : Span T eL eR (a :: l) out) (g : PlacedGlider) (hg : g.kind = .Ebar) (j : Free.Joined [g, a])
    (o : g.hi ≤ a.lo) (m : ∀ t, t ≤ T → (advanceN t g).hi + 13 ≤ eL t) : LeftFree eL T g (a :: l) := by
  refine ⟨fun t ht => by have := m t ht; omega, fun t ht => ?_⟩
  have F := (frame h [g] [] ⟨j.1, by simpa using h.inJoined⟩
    ⟨by omega, by simpa using h.inOrder⟩ (Quiet.flies_one g) trivial (fun _ _ => trivial) trivial
    (fun s hs w e => by
      have : g = w := Option.some.inj e
      subst this
      have := m s hs
      omega) (fun _ _ _ e => by cases e)).2.2.2
  simp only [List.append_nil] at F
  have gm := m t ht
  exact Quiet.quiet_glue _ (rowOf [advanceN t g]) (evolve t (rowOf (a :: l))) (advanceN t g).hi (eL t) gm
    (fun i hi => (F t ht i).1 g rfl hi)
    (fun i hi => (F t ht i).2.1 (fun w e => by
      have : g = w := Option.some.inj e
      subst this
      exact hi) (fun _ e => by cases e))
    (Quiet.one_quiet _ (Or.inr ((advanceN_spec t g).1.trans hg))) (h.quiet t ht)

theorem rightFree_of_margin {T : Nat} {eL eR : Nat → Int} {inp out q : List PlacedGlider}
    (h : Span T eL eR inp out) (j : Free.Joined (inp ++ q)) (o : Free.Apart 0 (inp ++ q)) (fl : Free.Flies q)
    (oq : Free.Apart 0 (q.map (advanceN T)))
    (m : ∀ t, t ≤ T → ∀ g, q.head? = some g → eR t + 13 ≤ (advanceN t g).lo)
    (qq : ∀ t, Quiet.Quiet (rowOf (q.map (advanceN t)))) : RightFree eR T inp q := by
  refine ⟨fun g hg t ht => by have := m t ht g hg; omega, fun t ht => ?_⟩
  cases q with
  | nil =>
    rw [List.append_nil]
    exact h.quiet t ht
  | cons b q =>
    have F := (frame h [] (b :: q) j o trivial fl (fun _ _ => trivial) oq (fun _ _ _ e => by cases e)
      (fun s hs w e => by
        have : b = w := Option.some.inj e
        subst this
        have := m s hs b rfl
        omega)).2.2.2
    simp only [List.nil_append] at F
    have bm := m t ht b rfl
    exact Quiet.quiet_glue _ (evolve t (rowOf inp)) (rowOf ((b :: q).map (advanceN t))) (eR t) (advanceN t b).lo bm
      (fun i hi => (F t ht i).2.1 (fun _ e => by cases e) (fun w e => by
        have : b = w := Option.some.inj e
        subst this
        exact hi))
      (fun i hi => (F t ht i).2.2 b rfl hi) (h.quiet t ht) (qq t)

def clusterB (q : List PlacedGlider) (r : Nat) : Bool :=
  match q.map (advanceN r), (q.map (advanceN r)).getLast? with
  | a :: l, some z => apartB (a :: l) && Quiet.quietB (a :: l) a z
  | _, _ => true

theorem cluster_quiet (q : List PlacedGlider) (k : ∀ g, g ∈ q → g.kind = .Ebar) (j : Free.Joined q)
    (c : (List.range 30).all (clusterB q) = true) (t : Nat) : Quiet.Quiet (rowOf (q.map (advanceN t))) := by
  cases q with
  | nil => exact fun i => ether_quiet_at _ i 0 (fun _ _ => rfl)
  | cons g q =>
    have base : Quiet.Quiet (rowOf ((g :: q).map (advanceN (t % 30)))) := by
      have x := List.all_eq_true.mp c (t % 30) (List.mem_range.mpr (by omega))
      have J := joined_advance (t % 30) _ j
      unfold clusterB at x
      obtain ⟨z, hz⟩ : ∃ z, ((g :: q).map (advanceN (t % 30))).getLast? = some z :=
        ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      rw [hz] at x
      rw [List.map_cons] at x hz J ⊢
      simp only [Bool.and_eq_true] at x
      exact Quiet.quietB_spec _ z _ hz (apart_spec _ x.1) J x.2
    have e : (g :: q).map (advanceN t) =
        ((g :: q).map (advanceN (t % 30))).map (Meeting.slide (-8 * ((t / 30 : Nat) : Int))) := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => ebar_period p (k p hp) t
    rw [e]
    exact Quiet.quiet_slide _ _ (by simp) base

def leftB (d : Check.Data) (lim : Int) : Bool :=
  d.edges.zipIdx.all fun e => decide (lim ≤ e.1.1 + 8 * ((e.2 / 30 : Nat) : Int))

theorem leftB_spec (d : Check.Data) (lim : Int) (h : leftB d lim = true) (len : d.edges.length = d.T + 1)
    (t : Nat) (ht : t ≤ d.T) : lim ≤ edgeL d t + 8 * ((t / 30 : Nat) : Int) := by
  have hl : t < d.edges.length := by omega
  have m : (d.edges[t], t) ∈ d.edges.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hl
  have x := of_decide_eq_true (List.all_eq_true.mp h _ m)
  have e : edgeL d t = (d.edges[t]).1 := by
    unfold edgeL
    rw [List.getElem?_eq_getElem hl]
    rfl
  rw [e]
  exact x

def rightB (d : Check.Data) (g : PlacedGlider) : Bool :=
  d.edges.zipIdx.all fun e => decide (e.1.2 + 13 ≤ (advanceN (e.2 % 30) g).lo - 8 * ((e.2 / 30 : Nat) : Int))

theorem rightB_spec (d : Check.Data) (g : PlacedGlider) (hg : g.kind = .Ebar) (h : rightB d g = true)
    (len : d.edges.length = d.T + 1) (t : Nat) (ht : t ≤ d.T) : edgeR d t + 13 ≤ (advanceN t g).lo := by
  have hl : t < d.edges.length := by omega
  have m : (d.edges[t], t) ∈ d.edges.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hl
  have x := of_decide_eq_true (List.all_eq_true.mp h _ m)
  have e : edgeR d t = (d.edges[t]).2 := by
    unfold edgeR
    rw [List.getElem?_eq_getElem hl]
    rfl
  have l : (advanceN t g).lo = (advanceN (t % 30) g).lo + -8 * ((t / 30 : Nat) : Int) := by
    rw [ebar_period g hg t]
    exact moveBy_lo _ _
  dsimp only at x
  omega

theorem period_slide (g : PlacedGlider) (t : Nat) :
    advanceN t g = Meeting.slide (g.kind.returns.d * ((t / g.kind.returns.T : Nat) : Int))
      (advanceN (t % g.kind.returns.T) g) := by
  have gt := g.ht
  have hT := g.kind.returns.pos
  have back : advanceN (g.kind.returns.T * (t / g.kind.returns.T)) g =
      Meeting.slide (g.kind.returns.d * ((t / g.kind.returns.T : Nat) : Int)) g := by
    have s := advanceN_spec (g.kind.returns.T * (t / g.kind.returns.T)) g
    refine Meeting.glider_ext _ _ s.1 ?_ ?_
    · rw [s.2.1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt gt]
      rfl
    · rw [s.2.2, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt gt, Nat.zero_add]
      rfl
  have split : advanceN t g =
      advanceN (t % g.kind.returns.T) (advanceN (g.kind.returns.T * (t / g.kind.returns.T)) g) := by
    rw [← advanceN_plus, Nat.mod_add_div]
  rw [split, back, advanceN_slide]

def quietGo (f : Frame) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | t, w, k + 1 => bitsAgree (matchF f.N w) 0 t (f.N - t - 13) && quietGo f (t + 1) (bitStep f.N w) k

theorem quietGo_spec (f : Frame) : ∀ (n t w : Nat), quietGo f t w n = true →
    ∀ k, k < n → bitsAgree (matchF f.N (bitRun f.N k w)) 0 (t + k) (f.N - (t + k) - 13) = true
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
  (gs.map Crossing.piece).all (fun p => decide (f.L ≤ p.1)) &&
    (gs.map Crossing.piece).all (fun p => decide (p.1 + p.2.2.1 ≤ f.R)) && decide (f.L ≤ f.R) &&
    quietGo f 0 (Check.start gs f) (T + 1)

theorem quietRun_spec (gs : List PlacedGlider) (ne : gs ≠ []) (T : Nat) (h : quietRunB gs T = true) :
    Silent T gs := by
  intro t ht j
  unfold quietRunB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hL, hR⟩, hLR⟩, run⟩ := h
  generalize hf0 : Check.frame gs T = f at hL hR hLR run
  have fP : f.P = leftEther gs := by rw [← hf0]; rfl
  have fQ : f.Q = rightEther gs := by rw [← hf0]; exact rightEther_eq gs _ ne
  have fa : f.a = f.L - 2 * T - margin := by rw [← hf0]; rfl
  have fN : f.N = (f.R - f.L).toNat + 4 * T + 2 * margin := by rw [← hf0]; rfl
  have m30 : margin = 30 := rfl
  have row0 : rowOf gs = placeRow f.P (gs.map Crossing.piece) := by rw [fP]; exact rowOf_eq gs ne
  have w0 : Check.start gs f = bitsOf (rowOf gs) f.a f.N := by rw [row0, bitsOf_placeRow]; rfl
  have left : ∀ (i : Int), i < f.L - t → evolve t (rowOf gs) i = etherRow (i + f.P + 4 * t) := by
    intro i hi
    have h0 : ∀ j, j < f.L → rowOf gs j = etherAt f.P j := by
      intro j hj; rw [row0, placeRow_left _ _ f.L j hL hj]; rfl
    rw [evolve_agree_left h0 t i hi, evolve_etherAt]
  have right : ∀ (i : Int), f.R + t ≤ i → evolve t (rowOf gs) i = etherRow (i + f.Q + 4 * t) := by
    intro i hi
    have h0 : ∀ j, f.R ≤ j → rowOf gs j = etherAt f.Q j := by
      intro j hj
      rw [row0, placeRow_right _ _ f.R j hR hj, rightEther_eq gs _ ne, fQ]; rfl
    rw [evolve_agree_right h0 t i hi, evolve_etherAt]
  have cells : ∀ k : Nat, t ≤ k → k < f.N - t →
      (bitRun f.N t (Check.start gs f)).testBit k = evolve t (rowOf gs) (f.a + k) := by
    intro k h1 h2
    have := bitRun_sound (Nat.le_refl _) (holds_bitsOf (rowOf gs) f.a f.N) t k (by omega) h2
    rw [w0]; exact this.symm
  by_cases c : j + 13 < f.L - t
  · exact ether_quiet_at _ j (f.P + 4 * t) (fun k hk => by rw [left _ (by omega)]; congr 1; omega)
  by_cases c2 : f.R + t ≤ j
  · exact ether_quiet_at _ j (f.Q + 4 * t) (fun k hk => by rw [right _ (by omega)]; congr 1; omega)
  intro hs
  have len14 : spatialF.length = 14 := by decide
  have sq := quietGo_spec f (T + 1) 0 _ run t (by omega)
  rw [Nat.zero_add] at sq
  have q := bitsAgree_testBit sq
  have bad : (matchF f.N (bitRun f.N t (Check.start gs f))).testBit (j - f.a).toNat = true := by
    apply matchF_testBit _ _ _ (by omega)
    intro p hp
    obtain ⟨-, lt, ep⟩ := List.mem_zipIdx hp
    simp only [Nat.zero_add, Nat.sub_zero] at lt ep
    rw [cells _ (by omega) (by omega),
      show f.a + (((j - f.a).toNat + p.2 : Nat) : Int) = j + (p.2 : Int) by omega, ep]
    have := congrArg (fun l => l[p.2]?) hs
    simp only [spatial, List.getElem?_map, List.getElem?_range lt] at this
    rw [List.getElem?_eq_getElem lt] at this
    exact Option.some.inj this
  have z := q (j - f.a).toNat (by omega) (by omega)
  rw [bad, Nat.zero_testBit] at z
  exact Bool.noConfusion z

def headB (d : Check.Data) (g : PlacedGlider) : Bool :=
  d.edges.zipIdx.all fun e => decide (e.1.2 + 2 ≤ (advanceN (e.2 % g.kind.returns.T) g).lo +
    g.kind.returns.d * ((e.2 / g.kind.returns.T : Nat) : Int))

theorem rightFree_of_run (d : Check.Data) (inp q : List PlacedGlider) (b : PlacedGlider) (ne : inp ≠ [])
    (hb : q.head? = some b) (len : d.edges.length = d.T + 1) (near : headB d b = true)
    (run : quietRunB (inp ++ q) d.T = true) : RightFree (edgeR d) d.T inp q := by
  refine ⟨fun g hg t ht => ?_, quietRun_spec _ (by simp [ne]) _ run⟩
  rw [hb] at hg
  cases hg
  have hl : t < d.edges.length := by omega
  have mem : (d.edges[t], t) ∈ d.edges.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hl
  have x := of_decide_eq_true (List.all_eq_true.mp near _ mem)
  have e : edgeR d t = (d.edges[t]).2 := by
    unfold edgeR
    rw [List.getElem?_eq_getElem hl]
    rfl
  have l : (advanceN t b).lo = (advanceN (t % b.kind.returns.T) b).lo +
      b.kind.returns.d * ((t / b.kind.returns.T : Nat) : Int) := by
    rw [period_slide b t]
    exact moveBy_lo _ _
  dsimp only at x
  omega

def marginB (d : Check.Data) (k : GliderKind) (g0 : PlacedGlider) (dm : Int) : Bool :=
  let hs := (List.range k.returns.T).map fun r => (advanceN r g0).hi
  d.edges.zipIdx.all fun e => decide (hs.getD (e.2 % k.returns.T) 0 +
    k.returns.d * ((e.2 / k.returns.T : Nat) : Int) + dm + 13 ≤ e.1.1)

theorem marginB_of_lows (d : Check.Data) (k : GliderKind) (g0 : PlacedGlider) (dm : Int) (lows : List Int)
    (walk : d.edges.zipIdx.all (fun e => decide (lows.getD (e.2 % k.returns.T) 0 +
      k.returns.d * ((e.2 / k.returns.T : Nat) : Int) ≤ e.1.1)) = true)
    (phases : (List.range k.returns.T).all (fun r => decide ((advanceN r g0).hi + dm + 13 ≤ lows.getD r 0)) = true) :
    marginB d k g0 dm = true := by
  refine List.all_eq_true.mpr fun e he => decide_eq_true ?_
  have r : e.2 % k.returns.T < k.returns.T := Nat.mod_lt _ k.returns.pos
  have x := of_decide_eq_true (List.all_eq_true.mp walk e he)
  have y := of_decide_eq_true (List.all_eq_true.mp phases _ (List.mem_range.mpr r))
  have v : ((List.range k.returns.T).map fun r => (advanceN r g0).hi).getD (e.2 % k.returns.T) 0 =
      (advanceN (e.2 % k.returns.T) g0).hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r]
    rfl
  rw [v]
  omega

theorem hi_by_period (g : PlacedGlider) (t : Nat) : (advanceN t g).hi =
    (advanceN (t % g.kind.returns.T) g).hi + g.kind.returns.d * ((t / g.kind.returns.T : Nat) : Int) := by
  rw [period_slide g t]
  exact moveBy_hi _ _

theorem margin_spec (d : Check.Data) (k : GliderKind) (s : Fin k.returns.T) (dm : Int)
    (h : marginB d k (Quiet.base k s) dm = true) (len : d.edges.length = d.T + 1) (g : PlacedGlider)
    (e : g = Meeting.slide g.d (Quiet.base k s)) (le : g.d ≤ dm) (t : Nat) (ht : t ≤ d.T) :
    (advanceN t g).hi + 13 ≤ edgeL d t := by
  have hl : t < d.edges.length := by omega
  have mem : (d.edges[t], t) ∈ d.edges.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem hl
  have x := of_decide_eq_true (List.all_eq_true.mp h _ mem)
  have r : t % k.returns.T < k.returns.T := Nat.mod_lt _ k.returns.pos
  have v : ((List.range k.returns.T).map fun r => (advanceN r (Quiet.base k s)).hi).getD (t % k.returns.T) 0 =
      (advanceN (t % k.returns.T) (Quiet.base k s)).hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r]
    rfl
  dsimp only at x
  rw [v] at x
  have ee : edgeL d t = (d.edges[t]).1 := by
    unfold edgeL
    rw [List.getElem?_eq_getElem hl]
    rfl
  have a : (advanceN t g).hi = (advanceN t (Quiet.base k s)).hi + g.d := by
    have y : advanceN t g = Meeting.slide g.d (advanceN t (Quiet.base k s)) := by
      rw [← advanceN_slide, ← e]
    rw [y]
    exact moveBy_hi _ _
  have b : (advanceN t (Quiet.base k s)).hi = (advanceN (t % k.returns.T) (Quiet.base k s)).hi +
      k.returns.d * ((t / k.returns.T : Nat) : Int) := by
    have y := period_slide (Quiet.base k s) t
    change advanceN t (Quiet.base k s) = Meeting.slide (k.returns.d * ((t / k.returns.T : Nat) : Int))
      (advanceN (t % k.returns.T) (Quiet.base k s)) at y
    rw [y]
    exact moveBy_hi _ _
  omega

def pathB : List PlacedGlider → Int → Bool
  | a :: b :: rest, r =>
    match upBetween 0 a b with
    | some u => pathB (b :: rest) (r - u)
    | none => false
  | _, r => r % 6 == 0

theorem path_of : ∀ (l : List PlacedGlider) (r : Int), pathB l r = true → PathUp l r
  | [], _, h => by simpa [pathB, PathUp] using h
  | [_], _, h => by simpa [pathB, PathUp] using h
  | a :: b :: rest, r, h => by
    unfold pathB at h
    split at h
    · rename_i u e
      exact ⟨u, e, path_of (b :: rest) (r - u) h⟩
    · exact Bool.noConfusion h

def rejFits (p : PlacedGlider) (c : Check.Code) : Bool :=
  joinedB [Check.glider c, p] && upB (Check.glider c) p 2

def rejStart (p : PlacedGlider) : Check.Code :=
  ((List.range 84).findSome? fun (k : Nat) => (List.range 3).findSome? fun t =>
    let c : Check.Code := (.A3, t, p.d - 130 - (k : Int))
    if rejFits p c then some c else none).getD (.A3, 0, 0)

def headOf (l : List PlacedGlider) : PlacedGlider := l.getD 0 (Check.glider (.Ebar, 0, 0))

theorem chainBlock (b : Block) (h : (b != .A && b != .B && b != .C) = true) : BlockDesign.ChainBlock b := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem chainBlocks (l : List Block) (h : l.all (fun b => b != .A && b != .B && b != .C) = true) :
    ∀ b ∈ l, BlockDesign.ChainBlock b :=
  fun b hb => chainBlock b (List.all_eq_true.mp h b hb)

theorem same_a3 (a a' : PlacedGlider) (ha : a.kind = .A3) (ha' : a'.kind = .A3) : Same [a'] [a] := by
  have T : GliderKind.A3.returns.T = 3 := by decide +kernel
  have at3 := a.ht
  have at3' := a'.ht
  rw [ha, T] at at3
  rw [ha', T] at at3'
  have s := advanceN_spec ((a'.t + 3 - a.t) % 3) a
  rw [ha, T] at s
  refine ⟨0, (a'.t + 3 - a.t) % 3, a'.d - (advanceN ((a'.t + 3 - a.t) % 3) a).d, ?_⟩
  show [a'] = [Meeting.slide _ (advanceN ((a'.t + 3 - a.t) % 3) a)]
  refine congrArg (fun x => [x]) (Meeting.glider_ext _ _ (ha'.trans s.1.symm) ?_ ?_)
  · show a'.t = (advanceN ((a'.t + 3 - a.t) % 3) a).t
    rw [s.2.1]
    omega
  · show a'.d = (advanceN ((a'.t + 3 - a.t) % 3) a).d +
      (a'.d - (advanceN ((a'.t + 3 - a.t) % 3) a).d)
    omega

theorem leftFree_glue {T : Nat} {eL eR : Nat → Int} {a : PlacedGlider} {l out : List PlacedGlider}
    (h : Span T eL eR (a :: l) out) (g : PlacedGlider) (j : Free.Joined [g, a]) (o : g.hi ≤ a.lo)
    (q : ∀ t, Quiet.Quiet (rowOf [advanceN t g])) (m : ∀ t, t ≤ T → (advanceN t g).hi + 13 ≤ eL t) :
    LeftFree eL T g (a :: l) := by
  refine ⟨fun t ht => by have := m t ht; omega, fun t ht => ?_⟩
  have F := (frame h [g] [] ⟨j.1, by simpa using h.inJoined⟩
    ⟨by omega, by simpa using h.inOrder⟩ (Quiet.flies_one g) trivial (fun _ _ => trivial) trivial
    (fun s hs w e => by
      have : g = w := Option.some.inj e
      subst this
      have := m s hs
      omega) (fun _ _ _ e => by cases e)).2.2.2
  simp only [List.append_nil] at F
  have gm := m t ht
  exact Quiet.quiet_glue _ (rowOf [advanceN t g]) (evolve t (rowOf (a :: l))) (advanceN t g).hi (eL t) gm
    (fun i hi => (F t ht i).1 g rfl hi)
    (fun i hi => (F t ht i).2.1 (fun w e => by
      have : g = w := Option.some.inj e
      subst this
      exact hi) (fun _ e => by cases e))
    (q t) (h.quiet t ht)

theorem slid_hi (g g0 : PlacedGlider) (e : g = Meeting.slide g.d g0) (t : Nat) :
    (advanceN t g).hi = (advanceN t g0).hi + g.d := by
  have y : advanceN t g = Meeting.slide g.d (advanceN t g0) := by rw [← advanceN_slide, ← e]
  rw [y]
  exact moveBy_hi _ _

def pairOne (d : Check.Data) (a i1 : PlacedGlider) (s : Fin GliderKind.Ebar.returns.T) : Bool :=
  marginB d .Ebar (Quiet.base .Ebar s) (min (a.lo - 32 - (Quiet.base .Ebar s).hi)
    (i1.lo - 32 - (advanceN d.T (Quiet.base .Ebar s)).hi))

theorem pairBehind_of (d : Check.Data) (a i1 : PlacedGlider) (l r out : List PlacedGlider)
    (h : Span d.T (edgeL d) (edgeR d) (a :: l ++ r) (i1 :: out)) (len : d.edges.length = d.T + 1)
    (ok : ∀ s, pairOne d a i1 s = true) : Clauses.PairBehind (edgeL d) d.T (a :: l) r (i1 :: out) := by
  intro g x y hx hy hg j gap far
  have : a = x := Option.some.inj hx
  subst this
  have : i1 = y := Option.some.inj hy
  subst this
  have G : pairGap = 32 := rfl
  have al := lo_hi a
  obtain ⟨s, e⟩ := Quiet.eq_base g _ hg
  have now : g.hi = (Quiet.base .Ebar s).hi + g.d := slid_hi g _ e 0
  have later := slid_hi g _ e d.T
  exact leftFree_glue h g j (by omega)
    (fun t => Quiet.one_quiet _ (Or.inr ((advanceN_spec t g).1.trans hg)))
    (fun t ht => margin_spec d .Ebar s _ (ok s) len g e (by omega) t ht)

def a4DriftB : Bool :=
  (List.finRange GliderKind.A4.returns.T).all fun s => (List.range 3).all fun r =>
    decide ((Quiet.base .A4 s).hi ≤ (advanceN r (Quiet.base .A4 s)).hi + 16)

theorem a4_drift_ok : a4DriftB = true := by decide +kernel

theorem a4_start (g : PlacedGlider) (h : g.kind = .A4) (t : Nat) : g.hi ≤ (advanceN t g).hi + 16 := by
  obtain ⟨s, e⟩ := Quiet.eq_base g _ h
  have r : (Quiet.base .A4 s).hi ≤ (advanceN (t % 3) (Quiet.base .A4 s)).hi + 16 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp a4_drift_ok s (List.mem_finRange s)) (t % 3)
      (List.mem_range.mpr (by omega)))
  have a := slid_hi g _ e (t % 3)
  have b : g.hi = (Quiet.base .A4 s).hi + g.d := slid_hi g _ e 0
  have c : (advanceN t g).hi = (advanceN (t % 3) g).hi + 2 * ((t / 3 : Nat) : Int) := by
    have x := period_slide g t
    rw [h] at x
    rw [x]
    exact moveBy_hi _ _
  omega

theorem a4_row_one : ∀ s : Fin GliderKind.A4.returns.T, Quiet.oneB (Quiet.base .A4 s) = true := by decide +kernel

theorem a4_row_quiet (g : PlacedGlider) (h : g.kind = .A4) : Quiet.Quiet (rowOf [g]) := by
  obtain ⟨s, e⟩ := Quiet.eq_base g _ h
  have q := Quiet.quietB_spec (Quiet.base .A4 s) (Quiet.base .A4 s) [] rfl trivial trivial (a4_row_one s)
  have m := Quiet.quiet_slide g.d [Quiet.base .A4 s] (List.cons_ne_nil _ _) q
  rw [List.map_cons, List.map_nil, ← e] at m
  exact m

def ossOne (d : Check.Data) (a i1 : PlacedGlider) (s : Fin GliderKind.A4.returns.T) : Bool :=
  marginB d .A4 (Quiet.base .A4 s) (min (a.lo - 32 - (advanceN d.T (Quiet.base .A4 s)).hi)
    (i1.lo - 32 - (advanceN d.T (Quiet.base .A4 s)).hi))

theorem ossifierBehind_of (d : Check.Data) (a i1 : PlacedGlider) (l r out : List PlacedGlider)
    (h : Span d.T (edgeL d) (edgeR d) (a :: l ++ r) (i1 :: out)) (len : d.edges.length = d.T + 1)
    (ok : ∀ s, ossOne d a i1 s = true) : Clauses.OssifierBehind (edgeL d) d.T (a :: l) r (i1 :: out) := by
  intro g x y hx hy hg j gap far
  have : a = x := Option.some.inj hx
  subst this
  have : i1 = y := Option.some.inj hy
  subst this
  have G : pairGap = 32 := rfl
  have al := lo_hi (advanceN d.T g)
  obtain ⟨s, e⟩ := Quiet.eq_base g _ hg
  have later := slid_hi g _ e d.T
  have m := margin_spec d .A4 s _ (ok s) len g e (by omega)
  have start : g.hi ≤ a.lo := by
    have := a4_start g hg d.T
    omega
  exact leftFree_glue h g j start (fun t => a4_row_quiet _ ((advanceN_spec t g).1.trans hg)) m

theorem nextAt_of (d : Check.Data) (inp a : List PlacedGlider) (z h0 : PlacedGlider) (bs : List Block) (c : Block)
    (u : Int) (hz : a.getLast? = some z) (hb : (nextOf bs c).head? = some h0) (up : upB z (advanceN d.T h0) u = true)
    (hand : ∃ a0, a0.map (advanceN d.T) = a ∧ Clauses.HandsOver inp a0 (placed 0 0 (nextOf bs c))) :
    NextAt (Across fun x y => Up x y u) bs c 0 0 (edgeR d) inp d.T a := by
  refine ⟨?_, hand⟩
  rw [placed_zero]
  refine ⟨z, advanceN d.T h0, hz, ?_, up_of _ _ _ up⟩
  rw [List.head?_map, hb]
  rfl

theorem rawAt_of (d : Check.Data) (inp : List PlacedGlider) (z : PlacedGlider) (bs : List Block) (c : Block) (v : Int)
    (path : pathB (z :: ((nextOf bs c).map (advanceN d.T)).take 4) v = true)
    (hand : ∃ a0, a0.map (advanceN d.T) = [z] ∧ Clauses.HandsOver inp a0 (placed 0 0 (nextOf bs c))) :
    NextAt (AtRaw v) bs c 0 0 (edgeR d) inp d.T [z] := by
  refine ⟨?_, hand⟩
  rw [placed_zero]
  exact ⟨z, rfl, path_of _ _ path⟩

theorem rejects_of (b0 : Block) (hb0 : BlockDesign.ChainBlock b0) (d : Check.Data) (a a' p : PlacedGlider) (v : Int)
    (hp : (cluster [b0]).head? = some p) (ka : a.kind = .A3) (ka' : a'.kind = .A3)
    (meets : Meeting d.T (edgeL d) (edgeR d) (a :: cluster [b0]) [a']) (len : d.edges.length = d.T + 1)
    (up : upB a p 2 = true) (gap : gapsB 4 (period a p + 1) a p = true) (behind : leftB d (a.lo - 3) = true)
    (next : Clauses.NextMet [b0] [.I, .J] 2 0 3 0 0 (edgeR d) (a :: cluster [b0]) d.T [a'])
    (moved : UpAt a 0 false a' d.T false 0 v) :
    Clauses.Rejects b0 v [a] := by
  have fl : Free.Flies (cluster [b0]) := cluster_drop_flies [b0] (fun b hb => by
    rw [List.mem_singleton.mp hb]
    exact hb0) 0
  have clear : Clear [a] (cluster [b0]) :=
    ⟨flies_single a, fl, a, p, rfl, hp, fun m hm => gaps_spec 4 _ a p gap m (by omega)⟩
  have rej : Clauses.PairBehindRej (edgeL d) d.T [a] (cluster [b0]) := by
    intro g x hx hg j far
    have : a = x := Option.some.inj hx
    subst this
    have G : pairGap = 32 := rfl
    have al := lo_hi a
    refine leftFree_of_margin meets.span g hg j (by omega) (fun t ht => ?_)
    have h1 := ebar_hi g hg t
    have h2 := leftB_spec d _ behind len t ht
    omega
  exact ⟨[a], cluster [b0], same_refl _, same_refl _, ⟨a, p, rfl, hp, up_of _ _ _ up⟩, clear, d.T, edgeL d,
    edgeR d, [a'], meets, a, a', 0, 0, rfl, rfl, moved, (placed_zero _).symm, same_a3 a a' ka ka', rej, next⟩

theorem steps_same (x y : PlacedGlider) (k : y.kind = x.kind) (j : (x.rightPhase - y.leftPhase) % 14 = 0)
    (h : meetsB x.kind.returns.T x y = true) (m : Nat) : Free.Steps [advanceN m x, advanceN m y] := by
  have ey := period_slide y m
  rw [k] at ey
  rw [period_slide x m, ey]
  exact Free.steps_moveBy _ _ _ (Free.meet_steps _ _ (Free.pair_phase _ _ _ j)
    (Free.meets_spec _ _ _ h _ (Nat.mod_lt _ x.kind.returns.pos)))

theorem steps_wide (x y : PlacedGlider) (j : (x.rightPhase - y.leftPhase) % 14 = 0)
    (w : wideningB [x, y] = true) (m : Nat) : Free.Steps [advanceN m x, advanceN m y] := by
  have o := out_wide [x, y] (by simp [joinedB, j]) w
  have al : Free.Always [x, y] :=
    Free.always_of_pairs _ ⟨⟨o.1, fun n => by have := (o.2 n).1; omega⟩, trivial⟩
  exact al.1 m

theorem sep_wide (x z : PlacedGlider) (w : wideningB [x, z] = true) (m : Nat) :
    Free.Sep (advanceN m x) (advanceN m z) := by
  have s := widening_spec _ w
  have g0 : (advanceN m x).hi + 4 ≤ (advanceN m z).lo := (Free.apart_widening 4 m _ s).1
  have a := Free.advance_one (advanceN m x)
  have c := Free.advance_one (advanceN m z)
  have g1 : (advanceN m x).advance.hi + 4 ≤ (advanceN m z).advance.lo := by
    have y : (advanceN (m + 1) x).hi + 4 ≤ (advanceN (m + 1) z).lo := (Free.apart_widening 4 (m + 1) _ s).1
    rwa [Free.advanceN_succ, Free.advanceN_succ] at y
  unfold Free.Sep
  omega

def sepPeriodB (x z : PlacedGlider) : Bool :=
  (List.range x.kind.returns.T).all fun r => decide (Free.Sep (advanceN r x) (advanceN r z))

theorem sep_same (x z : PlacedGlider) (k : z.kind = x.kind) (h : sepPeriodB x z = true) (m : Nat) :
    Free.Sep (advanceN m x) (advanceN m z) := by
  have ez := period_slide z m
  rw [k] at ez
  rw [period_slide x m, ez]
  exact sep_moveBy _ _ _ (of_decide_eq_true (List.all_eq_true.mp h _
    (List.mem_range.mpr (Nat.mod_lt _ x.kind.returns.pos))))

end Margins

end Rule110
