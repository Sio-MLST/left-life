import Rule110.Run.Cluster.Handover

namespace Rule110

namespace ReadN

open Check Free Clauses Margins

def p : PlacedGlider := (cluster [.G]).getD 0 (Check.glider (.Ebar, 0, 0))

def fits (g : Check.Code) : Bool :=
  let c := Check.glider g
  joinedB [c, p] && overB c p 1 && gapsB 4 (period c p + 1) c p

def prev (o : Int) (c : Check.Code) : Check.Code :=
  ((List.range 200).findSome? fun (k : Nat) => (List.range 7).findSome? fun t =>
    let g : Check.Code := (.C2, t, c.2.2 - (k : Int))
    if joinedB [Check.glider g, Check.glider c] && (overBetween (Check.glider g) (Check.glider c) == some o)
    then some g else none).getD c

found tape : List Check.Code :=
  let d : Check.Code := ((List.range 300).findSome? fun (k : Nat) => (List.range 7).findSome? fun t =>
    let g : Check.Code := (.C2, t, p.d - (k : Int))
    if fits g then some g else none).getD (.C2, 0, 0)
  let c := prev 14 d
  let b := prev 10 c
  let a := prev 18 b
  [a, b, c, d]

def c1 : PlacedGlider := Check.glider (tape.getD 0 (.C2, 0, 0))

def c2 : PlacedGlider := Check.glider (tape.getD 1 (.C2, 0, 0))

def c3 : PlacedGlider := Check.glider (tape.getD 2 (.C2, 0, 0))

def c4 : PlacedGlider := Check.glider (tape.getD 3 (.C2, 0, 0))

theorem c4_ok : joinedB [c4, p] = true ∧ overB c4 p 1 = true := by
  set_option maxRecDepth 100000 in decide +kernel

def l : List PlacedGlider := [c1, c2, c3, c4]

def inp : List PlacedGlider := l ++ cluster [.G]

def stop (gs : List PlacedGlider) : Bool :=
  match gs with
  | [x, y, z] => (gs.map (·.kind) == [.Ebar, .Ebar, .A3]) && joinedB gs && meetsB 30 x y && wideningB [y, z]
  | _ => false

found run : Check.Data := search inp 1500 stop

def i1 : PlacedGlider := Check.glider (run.out.getD 0 (.Ebar, 0, 0))

def i2 : PlacedGlider := Check.glider (run.out.getD 1 (.Ebar, 0, 0))

def rej : PlacedGlider := Check.glider (run.out.getD 2 (.A3, 0, 0))

theorem out_eq : run.out.map Check.glider = [i1, i2, rej] := by
  have h : run.out = [run.out.getD 0 (.Ebar, 0, 0), run.out.getD 1 (.Ebar, 0, 0), run.out.getD 2 (.A3, 0, 0)] := by
    decide +kernel
  conv => lhs; rw [h]
  rfl

theorem checked : meetingB inp run = true := by decide +kernel

theorem len : run.edges.length = run.T + 1 := by decide +kernel

theorem out_flies : Free.Flies [i1, i2, rej] ∧ ∀ n, Free.Apart 0 ([i1, i2, rej].map (advanceN n)) := by
  have k1 : i1.kind = .Ebar := by decide +kernel
  have k2 : i2.kind = .Ebar := by decide +kernel
  have j : Free.Joined [i1, i2, rej] := joined_spec _ (by decide +kernel)
  have m12 : meetsB 30 i1 i2 = true := by decide +kernel
  have w : wideningB [i2, rej] = true := by decide +kernel
  have s12 : ∀ m, Free.Steps [advanceN m i1, advanceN m i2] := by
    intro m
    rw [ebar_period i1 k1 m, ebar_period i2 k2 m]
    exact Free.steps_moveBy _ _ _ (Free.meet_steps _ _ (Free.pair_phase _ _ _ j.1)
      (Free.meets_spec _ _ _ m12 _ (Nat.mod_lt _ (by omega))))
  have o23 := out_wide [i2, rej] (by decide +kernel) w
  have al : Free.Always [i2, rej] :=
    Free.always_of_pairs _ ⟨⟨o23.1 |> fun f => f, fun m => by have := (o23.2 m).1; omega⟩, trivial⟩
  have a3 : Free.Always [i1, i2, rej] := ⟨s12, al⟩
  have seps : ∀ m, Free.Seps ([i1, i2, rej].map (advanceN m)) := by
    intro m
    have x := s12 m
    have y := al.1 m
    refine ⟨Free.sep_of_wide _ (advanceN m i2) _ x.1.1 x.1.2.1 y.1.1 y.1.2.1 ?_, trivial⟩
    rw [(Free.advanceN_spec m i2).1, k2]
    exact wide_Ebar
  refine ⟨Free.flies_of_always _ _ j a3 seps, fun n => ?_⟩
  exact ⟨by have := (s12 n).1.1; omega, by have := (al.1 n).1.1; omega, trivial⟩

theorem meets : Meeting run.T (edgeL run) (edgeR run) inp [i1, i2, rej] := by
  have m := meeting_sound _ _ checked (by rw [out_eq]; exact out_flies.1) (by rw [out_eq]; exact out_flies.2)
  rwa [out_eq] at m

theorem tape_N : TapeChar .N l :=
  ⟨c1, c2, c3, c4, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    joined_spec _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem headG : (cluster [.G]).head? = some p := by rfl

theorem across : Across (fun d q => Over d q 1) l (cluster [.G]) :=
  ⟨c4, p, rfl, headG, over_of _ _ _ (by decide +kernel)⟩

theorem blockG : ∀ b ∈ ([.G] : List Block), BlockDesign.ChainBlock b := by
  intro b hb
  rw [List.mem_singleton.mp hb]
  exact ⟨by decide, by decide, by decide⟩

theorem blocksGH : ∀ b ∈ ([.G, .H] : List Block), BlockDesign.ChainBlock b := by
  intro b hb
  rcases List.mem_cons.mp hb with e | hb
  · rw [e]
    exact ⟨by decide, by decide, by decide⟩
  · rw [List.mem_singleton.mp hb]
    exact ⟨by decide, by decide, by decide⟩

theorem clear : Clear l (cluster [.G]) := by
  have fl : Free.Flies l := (out_wide l (by decide +kernel) (by decide +kernel)).1
  have fr : Free.Flies (cluster [.G]) := cluster_drop_flies [.G] blockG 0
  have g : gapsB 4 (period c4 p + 1) c4 p = true := by decide +kernel
  exact ⟨fl, fr, c4, p, rfl, headG, fun m hm => gaps_spec 4 _ c4 p g m (by omega)⟩

theorem across_tape : AcrossTape (cluster [.G]) run.T [i1, i2, rej] :=
  ⟨p, i1, headG, rfl, upAt_of _ _ _ _ _ _ _ _ (by decide +kernel)⟩

theorem reading : Reading [rej] 4 l [i1, i2, rej] :=
  ⟨c1, i1, i2, [rej], rej, rfl, rfl,
    ⟨by decide +kernel, by decide +kernel, up_of _ _ _ (by decide +kernel), over_of _ _ _ (by decide +kernel)⟩,
    same_refl _, rfl, overAt_of _ _ _ _ (by decide +kernel), up_of _ _ _ (by decide +kernel)⟩

def a4B (s : Fin GliderKind.A4.returns.T) : Bool := Quiet.oneB (Quiet.base .A4 s)

theorem a4_one : ∀ s : Fin GliderKind.A4.returns.T, a4B s = true := by decide +kernel

theorem a4_quiet (g : PlacedGlider) (h : g.kind = .A4) : Quiet.Quiet (rowOf [g]) := by
  obtain ⟨s, e⟩ := Quiet.eq_base g _ h
  have q := Quiet.quietB_spec (Quiet.base .A4 s) (Quiet.base .A4 s) [] rfl trivial trivial (a4_one s)
  have m := Quiet.quiet_slide g.d [Quiet.base .A4 s] (List.cons_ne_nil _ _) q
  rw [List.map_cons, List.map_nil, ← e] at m
  exact m

theorem leftFree_glue (g : PlacedGlider) (j : Free.Joined [g, c1]) (o : g.hi ≤ c1.lo)
    (q : ∀ t, Quiet.Quiet (rowOf [advanceN t g])) (m : ∀ t, t ≤ run.T → (advanceN t g).hi + 13 ≤ edgeL run t) :
    LeftFree (edgeL run) run.T g inp := by
  refine ⟨fun t ht => by have := m t ht; omega, fun t ht => ?_⟩
  have h : Span run.T (edgeL run) (edgeR run) inp [i1, i2, rej] := meets.span
  have F := (frame h [g] [] ⟨j.1, by simpa [inp, l] using h.inJoined⟩
    ⟨by omega, by simpa [inp, l] using h.inOrder⟩ (Quiet.flies_one g) trivial (fun _ _ => trivial) trivial
    (fun s hs w e => by
      have : g = w := Option.some.inj e
      subst this
      have := m s hs
      omega) (fun _ _ _ e => by cases e)).2.2.2
  simp only [List.append_nil] at F
  have gm := m t ht
  exact Quiet.quiet_glue _ (rowOf [advanceN t g]) (evolve t (rowOf inp)) (advanceN t g).hi (edgeL run t) gm
    (fun i hi => (F t ht i).1 g rfl hi)
    (fun i hi => (F t ht i).2.1 (fun w e => by
      have : g = w := Option.some.inj e
      subst this
      exact hi) (fun _ e => by cases e))
    (q t) (h.quiet t ht)

def pairOne (s : Fin GliderKind.Ebar.returns.T) : Bool :=
  marginB run .Ebar (Quiet.base .Ebar s) (min (c1.lo - 32 - (Quiet.base .Ebar s).hi)
    (i1.lo - 32 - (advanceN run.T (Quiet.base .Ebar s)).hi))

found lows : List Int := (List.range GliderKind.Ebar.returns.T).map fun r =>
  ((run.edges.zipIdx.filter fun e => e.2 % GliderKind.Ebar.returns.T == r).map fun e =>
    e.1.1 - GliderKind.Ebar.returns.d * ((e.2 / GliderKind.Ebar.returns.T : Nat) : Int)).foldl min 1000000

theorem lows_ok : run.edges.zipIdx.all (fun e => decide (lows.getD (e.2 % GliderKind.Ebar.returns.T) 0 +
    GliderKind.Ebar.returns.d * ((e.2 / GliderKind.Ebar.returns.T : Nat) : Int) ≤ e.1.1)) = true := by decide +kernel

theorem phase_ok : ∀ s : Fin GliderKind.Ebar.returns.T, (List.range GliderKind.Ebar.returns.T).all (fun r =>
    decide ((advanceN r (Quiet.base .Ebar s)).hi + min (c1.lo - 32 - (Quiet.base .Ebar s).hi)
      (i1.lo - 32 - ((advanceN (run.T % (Quiet.base .Ebar s).kind.returns.T) (Quiet.base .Ebar s)).hi +
        (Quiet.base .Ebar s).kind.returns.d * ((run.T / (Quiet.base .Ebar s).kind.returns.T : Nat) : Int))) + 13 ≤
      lows.getD r 0)) = true := by decide +kernel

theorem pair_ok : ∀ s : Fin GliderKind.Ebar.returns.T, pairOne s = true := by
  intro s
  refine marginB_of_lows run .Ebar _ _ lows lows_ok ?_
  rw [hi_by_period (Quiet.base .Ebar s) run.T]
  exact phase_ok s

theorem slid_hi (g g0 : PlacedGlider) (e : g = Meeting.slide g.d g0) (t : Nat) :
    (advanceN t g).hi = (advanceN t g0).hi + g.d := by
  have y : advanceN t g = Meeting.slide g.d (advanceN t g0) := by rw [← advanceN_slide, ← e]
  rw [y]
  exact moveBy_hi _ _

theorem pair_behind : Clauses.PairBehind (edgeL run) run.T l (cluster [.G]) [i1, i2, rej] := by
  intro g a h ha hh hg j gap far
  have : c1 = a := Option.some.inj ha
  subst this
  have : i1 = h := Option.some.inj hh
  subst this
  have G : pairGap = 32 := rfl
  have al := lo_hi c1
  obtain ⟨s, e⟩ := Quiet.eq_base g _ hg
  have now : g.hi = (Quiet.base .Ebar s).hi + g.d := slid_hi g _ e 0
  have later := slid_hi g _ e run.T
  refine leftFree_glue g j (by omega)
    (fun t => Quiet.one_quiet _ (Or.inr ((advanceN_spec t g).1.trans hg)))
    (fun t ht => margin_spec run .Ebar s _ (pair_ok s) len g e (by omega) t ht)

def q : List PlacedGlider := nextOf [.G] .H

def h0 : PlacedGlider := q.getD 0 (Check.glider (.Ebar, 0, 0))

found runH : Check.Data := Hand.follow run.T rej (nextOf [.G] .H)

theorem hands_H : ∃ a0, a0.map (advanceN run.T) = [rej] ∧
    Clauses.HandsOver inp a0 (placed 0 0 (nextOf [.G] .H)) := by
  have one : runH.out.length = 1 := by decide +kernel
  have ok : Hand.handsB inp (nextOf [.G] .H) run.T [i1, i2] [rej] runH = true := by decide +kernel
  rw [placed_zero]
  exact Hand.hands_pref (pref := [i1, i2]) (zs := [rej]) meets runH (Hand.fly_one runH one) ok

theorem up_H : Across (fun x y => Up x y 2) [rej] ((placed 0 0 (nextOf [.G] .H)).map (advanceN run.T)) := by
  rw [placed_zero]
  exact ⟨rej, advanceN run.T h0, rfl, by rfl, up_of _ _ _ (by decide +kernel)⟩

theorem new_met : Clauses.NewMet 2 0 0 (edgeR run) inp run.T [i1, i2, rej] := by
  refine ⟨i1, i2, [rej], rfl, fun c hc => ?_, fun h => ?_, fun h => ?_⟩
  · rw [List.mem_singleton.mp hc]
    exact ⟨up_H, hands_H⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

end ReadN

namespace ReadN

open Check Free Clauses Margins

theorem oss_ok : ∀ s, Margins.ossOne run c1 i1 s = true := by decide +kernel

theorem ossifier_behind : Clauses.OssifierBehind (edgeL run) run.T l (cluster [.G]) [i1, i2, rej] :=
  Margins.ossifierBehind_of run c1 i1 [c2, c3, c4] (cluster [.G]) [i2, rej] meets.span len oss_ok

theorem next_over : Clauses.NextOver [.G] .H 0 0 i2 1 run.T := by
  intro h e
  have y : ((Clauses.placed 0 0 (Clauses.nextOf [.G] .H)).map (advanceN run.T)).head? =
      some (advanceN run.T h0) := by
    rw [Margins.placed_zero, List.head?_map]
    rfl
  rw [y] at e
  have : advanceN run.T h0 = h := Option.some.inj e
  subst this
  exact over_of _ _ _ (by decide +kernel)

end ReadN

namespace ReadN

open Check Free Clauses Margins

end ReadN

open ReadN Clauses Check in
theorem reads_N_unbordered : Clauses.ReadsN [ReadN.rej] :=
  ⟨ReadN.l, cluster [.G], tape_N, Margins.same_refl _, across, clear, run.T, edgeL run, edgeR run, [i1, i2, rej],
    meets, 0, 0, (Margins.placed_zero _).symm, reading, across_tape, ⟨ossifier_behind, pair_behind⟩,
    new_met, fun a b c e => by
      have : i2 = b := by
        simp only [List.cons.injEq] at e
        exact e.2.1
      subst this
      exact next_over⟩

end Rule110
