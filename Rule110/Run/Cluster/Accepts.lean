import Rule110.Run.Cluster.Acc
import Rule110.Run.Cluster.Design

namespace Rule110

namespace Accepting

open Check Free Clauses Margins

def place (s : Nat × Int) (g : PlacedGlider) : PlacedGlider := Meeting.slide s.2 (advanceN s.1 g)

def input (s : Nat × Int) : List PlacedGlider := [place s ReadY.a1, place s ReadY.a2, place s ReadY.a3]

def fits (p : PlacedGlider) (s : Nat × Int) : Bool :=
  let c := place s ReadY.a3
  joinedB [c, p] && upB c p 5 && gapsB 4 (period c p + 1) c p

def startFor (p : PlacedGlider) : Nat × Int :=
  ((List.range 84).findSome? fun (k : Nat) => (List.range 3).findSome? fun m =>
    let s : Nat × Int := (m, p.d - 130 - (k : Int) - (advanceN m ReadY.a3).d)
    if fits p s then some s else none).getD (0, 0)

def inFlightB : List PlacedGlider → Bool
  | [x1, x2, x3] =>
    decide (x1.kind = .A) && decide (x2.kind = .A) && decide (x3.kind = .A) && joinedB [x1, x2, x3] &&
      meetsB x1.kind.returns.T x1 x2 && meetsB x2.kind.returns.T x2 x3 && sepPeriodB x1 x3
  | _ => false

theorem in_flies (s : Nat × Int) (h : inFlightB (input s) = true) : Free.Flies (input s) := by
  unfold input at h ⊢
  simp only [inFlightB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨u1, u2⟩, u3⟩, joined⟩, m12⟩, m23⟩, s13⟩ := h
  have j := joined_spec _ joined
  have s1 := steps_same _ _ (u2.trans u1.symm) j.1 m12
  have s2 := steps_same _ _ (u3.trans u2.symm) j.2.1 m23
  have t := sep_same _ _ (u3.trans u1.symm) s13
  exact Free.flies_of_always _ _ j ⟨s1, s2, trivial⟩ (fun m => ⟨t m, trivial⟩)

end Accepting

namespace AcceptsH

open Check Free Clauses Margins Accepting

def p : PlacedGlider := headOf (cluster [.H])

found start : Nat × Int := startFor p

theorem start_ok : fits p start = true := by decide +kernel

def l : List PlacedGlider := input start

def inp : List PlacedGlider := l ++ cluster [.H]

found run : Check.Data := searchSlips inp 1500 ReadY.passedB

def o1 : PlacedGlider := Check.glider (run.out.getD 0 (.Ebar, 0, 0))

def o2 : PlacedGlider := Check.glider (run.out.getD 1 (.Ebar, 0, 0))

def b1 : PlacedGlider := Check.glider (run.out.getD 2 (.A, 0, 0))

def b2 : PlacedGlider := Check.glider (run.out.getD 3 (.A, 0, 0))

def b3 : PlacedGlider := Check.glider (run.out.getD 4 (.A, 0, 0))

def a : List PlacedGlider := [b1, b2, b3]

def out : List PlacedGlider := [o1, o2, b1, b2, b3]

theorem out_eq : run.out.map Check.glider = out := by
  have h : run.out = [run.out.getD 0 (.Ebar, 0, 0), run.out.getD 1 (.Ebar, 0, 0), run.out.getD 2 (.A, 0, 0),
      run.out.getD 3 (.A, 0, 0), run.out.getD 4 (.A, 0, 0)] := by decide +kernel
  conv => lhs; rw [h]
  rfl

theorem checked : meetingB inp run = true := by decide +kernel

theorem len : run.edges.length = run.T + 1 := by decide +kernel

theorem out_flies : Free.Flies out ∧ ∀ n, Free.Apart 0 (out.map (advanceN n)) :=
  flies_acc out (by decide +kernel)

theorem meets : Meeting run.T (edgeL run) (edgeR run) inp out := by
  have m := meeting_sound _ _ checked (by rw [out_eq]; exact out_flies.1) (by rw [out_eq]; exact out_flies.2)
  rwa [out_eq] at m

theorem across : Across (fun d q => Up d q 5) l (cluster [.H]) := by
  have h : upB (place start ReadY.a3) p 5 = true := by decide +kernel
  exact ⟨_, p, rfl, by rfl, up_of _ _ _ h⟩

theorem clear : Clear l (cluster [.H]) := by
  have g : gapsB 4 (period (place start ReadY.a3) p + 1) (place start ReadY.a3) p = true := by decide +kernel
  exact ⟨in_flies start (by decide +kernel), cluster_drop_flies [.H] (chainBlocks _ (by decide)) 0, _, p, rfl, by rfl,
    fun m hm => gaps_spec 4 _ _ p g m (Nat.lt_succ_of_le hm)⟩

theorem same_in : Same l ReadY.acc := ⟨0, start.1, start.2, rfl⟩

def shift : Nat × Int :=
  let n := (b1.t + 3 - ReadY.a1.t) % 3
  (n, b1.d - (advanceN n ReadY.a1).d)

theorem same_out : Same a ReadY.acc := by
  have e : a = input shift := by
    have e1 : b1 = place shift ReadY.a1 :=
      Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have e2 : b2 = place shift ReadY.a2 :=
      Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have e3 : b3 = place shift ReadY.a3 :=
      Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    show [b1, b2, b3] = [place shift ReadY.a1, place shift ReadY.a2, place shift ReadY.a3]
    rw [← e1, ← e2, ← e3]
  exact ⟨0, shift.1, shift.2, e⟩

theorem moving : MovingData o1 o2 :=
  ⟨by decide +kernel, by decide +kernel, up_of _ _ _ (by decide +kernel), over_of _ _ _ (by decide +kernel)⟩

theorem pair_ok : ∀ s, pairOne run (place start ReadY.a1) o1 s = true := by decide +kernel

theorem pair_behind : Clauses.PairBehind (edgeL run) run.T l (cluster [.H]) out :=
  pairBehind_of run _ o1 [place start ReadY.a2, place start ReadY.a3] (cluster [.H]) [o2, b1, b2, b3]
    meets.span len pair_ok

theorem over_component : OverAt p o1 false 2 := overAt_of _ _ _ _ (by decide +kernel)

theorem slot : -slotBound ≤ 15 * (o1.d - p.d) - 4 * ((o1.t : Int) - p.t - run.T) ∧
    15 * (o1.d - p.d) - 4 * ((o1.t : Int) - p.t - run.T) ≤ slotBound :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem up_at : UpAt (place start ReadY.a1) 0 false o1 run.T false 0 0 := upAt_of _ _ _ _ _ _ _ _ (by decide +kernel)

theorem up_out : Up o2 b1 0 := up_of _ _ _ (by decide +kernel)

def h0 (c : Block) : PlacedGlider := headOf (nextOf [.H] c)

theorem up_I : Across (fun x y => Up x y 5) a ((Clauses.placed 0 0 (Clauses.nextOf [.H] .I)).map (advanceN run.T)) := by
  have u : upB b3 (advanceN run.T (h0 .I)) 5 = true := by decide +kernel
  rw [placed_zero]
  exact ⟨b3, _, rfl, by rfl, up_of _ _ _ u⟩

theorem over_I : Clauses.NextOver [.H] .I 0 0 o2 1 run.T := by
  intro h hh
  rw [placed_zero] at hh
  have e : h = advanceN run.T (h0 .I) := (Option.some.inj hh).symm
  rw [e]
  exact over_of _ _ _ (by decide +kernel)

theorem up_J : Across (fun x y => Up x y 5) a ((Clauses.placed 0 0 (Clauses.nextOf [.H] .J)).map (advanceN run.T)) := by
  have u : upB b3 (advanceN run.T (h0 .J)) 5 = true := by decide +kernel
  rw [placed_zero]
  exact ⟨b3, _, rfl, by rfl, up_of _ _ _ u⟩

theorem over_J : Clauses.NextOver [.H] .J 0 0 o2 1 run.T := by
  intro h hh
  rw [placed_zero] at hh
  have e : h = advanceN run.T (h0 .J) := (Option.some.inj hh).symm
  rw [e]
  exact over_of _ _ _ (by decide +kernel)

end AcceptsH

namespace AcceptsI

open Check Free Clauses Margins Accepting

def p : PlacedGlider := headOf (cluster [.I])

found start : Nat × Int := startFor p

theorem start_ok : fits p start = true := by decide +kernel

def l : List PlacedGlider := input start

def inp : List PlacedGlider := l ++ cluster [.I]

found run : Check.Data := searchSlips inp 1500 ReadY.passedB

def o1 : PlacedGlider := Check.glider (run.out.getD 0 (.Ebar, 0, 0))

def o2 : PlacedGlider := Check.glider (run.out.getD 1 (.Ebar, 0, 0))

def b1 : PlacedGlider := Check.glider (run.out.getD 2 (.A, 0, 0))

def b2 : PlacedGlider := Check.glider (run.out.getD 3 (.A, 0, 0))

def b3 : PlacedGlider := Check.glider (run.out.getD 4 (.A, 0, 0))

def a : List PlacedGlider := [b1, b2, b3]

def out : List PlacedGlider := [o1, o2, b1, b2, b3]

theorem out_eq : run.out.map Check.glider = out := by
  have h : run.out = [run.out.getD 0 (.Ebar, 0, 0), run.out.getD 1 (.Ebar, 0, 0), run.out.getD 2 (.A, 0, 0),
      run.out.getD 3 (.A, 0, 0), run.out.getD 4 (.A, 0, 0)] := by decide +kernel
  conv => lhs; rw [h]
  rfl

theorem checked : meetingB inp run = true := by decide +kernel

theorem len : run.edges.length = run.T + 1 := by decide +kernel

theorem out_flies : Free.Flies out ∧ ∀ n, Free.Apart 0 (out.map (advanceN n)) :=
  flies_acc out (by decide +kernel)

theorem meets : Meeting run.T (edgeL run) (edgeR run) inp out := by
  have m := meeting_sound _ _ checked (by rw [out_eq]; exact out_flies.1) (by rw [out_eq]; exact out_flies.2)
  rwa [out_eq] at m

theorem across : Across (fun d q => Up d q 5) l (cluster [.I]) := by
  have h : upB (place start ReadY.a3) p 5 = true := by decide +kernel
  exact ⟨_, p, rfl, by rfl, up_of _ _ _ h⟩

theorem clear : Clear l (cluster [.I]) := by
  have g : gapsB 4 (period (place start ReadY.a3) p + 1) (place start ReadY.a3) p = true := by decide +kernel
  exact ⟨in_flies start (by decide +kernel), cluster_drop_flies [.I] (chainBlocks _ (by decide)) 0, _, p, rfl, by rfl,
    fun m hm => gaps_spec 4 _ _ p g m (Nat.lt_succ_of_le hm)⟩

theorem same_in : Same l ReadY.acc := ⟨0, start.1, start.2, rfl⟩

def shift : Nat × Int :=
  let n := (b1.t + 3 - ReadY.a1.t) % 3
  (n, b1.d - (advanceN n ReadY.a1).d)

theorem same_out : Same a ReadY.acc := by
  have e : a = input shift := by
    have e1 : b1 = place shift ReadY.a1 :=
      Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have e2 : b2 = place shift ReadY.a2 :=
      Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have e3 : b3 = place shift ReadY.a3 :=
      Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    show [b1, b2, b3] = [place shift ReadY.a1, place shift ReadY.a2, place shift ReadY.a3]
    rw [← e1, ← e2, ← e3]
  exact ⟨0, shift.1, shift.2, e⟩

theorem moving : MovingData o1 o2 :=
  ⟨by decide +kernel, by decide +kernel, up_of _ _ _ (by decide +kernel), over_of _ _ _ (by decide +kernel)⟩

theorem pair_ok : ∀ s, pairOne run (place start ReadY.a1) o1 s = true := by decide +kernel

theorem pair_behind : Clauses.PairBehind (edgeL run) run.T l (cluster [.I]) out :=
  pairBehind_of run _ o1 [place start ReadY.a2, place start ReadY.a3] (cluster [.I]) [o2, b1, b2, b3]
    meets.span len pair_ok

theorem over_component : OverAt p o1 false 2 := overAt_of _ _ _ _ (by decide +kernel)

theorem slot : -slotBound ≤ 15 * (o1.d - p.d) - 4 * ((o1.t : Int) - p.t - run.T) ∧
    15 * (o1.d - p.d) - 4 * ((o1.t : Int) - p.t - run.T) ≤ slotBound :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem up_at : UpAt (place start ReadY.a1) 0 false o1 run.T false 0 4 := upAt_of _ _ _ _ _ _ _ _ (by decide +kernel)

theorem up_out : Up o2 b1 0 := up_of _ _ _ (by decide +kernel)

def h0 (c : Block) : PlacedGlider := headOf (nextOf [.I] c)

theorem up_I : Across (fun x y => Up x y 5) a ((Clauses.placed 0 0 (Clauses.nextOf [.I] .I)).map (advanceN run.T)) := by
  have u : upB b3 (advanceN run.T (h0 .I)) 5 = true := by decide +kernel
  rw [placed_zero]
  exact ⟨b3, _, rfl, by rfl, up_of _ _ _ u⟩

theorem over_I : Clauses.NextOver [.I] .I 0 0 o2 1 run.T := by
  intro h hh
  rw [placed_zero] at hh
  have e : h = advanceN run.T (h0 .I) := (Option.some.inj hh).symm
  rw [e]
  exact over_of _ _ _ (by decide +kernel)

theorem up_J : Across (fun x y => Up x y 5) a ((Clauses.placed 0 0 (Clauses.nextOf [.I] .J)).map (advanceN run.T)) := by
  have u : upB b3 (advanceN run.T (h0 .J)) 5 = true := by decide +kernel
  rw [placed_zero]
  exact ⟨b3, _, rfl, by rfl, up_of _ _ _ u⟩

theorem over_J : Clauses.NextOver [.I] .J 0 0 o2 1 run.T := by
  intro h hh
  rw [placed_zero] at hh
  have e : h = advanceN run.T (h0 .J) := (Option.some.inj hh).symm
  rw [e]
  exact over_of _ _ _ (by decide +kernel)

theorem raw_K : AtRaw 3 a ((Clauses.placed 0 0 (Clauses.nextOf [.I] .K)).map (advanceN run.T)) := by
  have path : pathB (b3 :: ((nextOf [.I] .K).map (advanceN run.T)).take 4) 3 = true := by decide +kernel
  rw [placed_zero]
  exact ⟨b3, rfl, path_of _ _ path⟩

theorem read_K : Clauses.NextReadRaw [.I] .K 0 0 o2 14 run.T := by
  have s : LeaderDesign.stepB [o2, advanceN run.T ((nextOf [.I] .K).getD 3 (Check.glider (.Ebar, 0, 0)))] 0 1 14 = true := by
    decide +kernel
  obtain ⟨x, y, ex, ey, st⟩ := LeaderDesign.step_spec _ _ _ _ s
  have hx : x = o2 := (Option.some.inj ex).symm
  have hy := (Option.some.inj ey).symm
  refine ⟨y, ?_, hx ▸ st⟩
  rw [placed_zero, hy]
  rfl

theorem raw_L : AtRaw 0 a ((Clauses.placed 0 0 (Clauses.nextOf [.I] .L)).map (advanceN run.T)) := by
  have path : pathB (b3 :: ((nextOf [.I] .L).map (advanceN run.T)).take 4) 0 = true := by decide +kernel
  rw [placed_zero]
  exact ⟨b3, rfl, path_of _ _ path⟩

theorem read_L : Clauses.NextReadRaw [.I] .L 0 0 o2 14 run.T := by
  have s : LeaderDesign.stepB [o2, advanceN run.T ((nextOf [.I] .L).getD 3 (Check.glider (.Ebar, 0, 0)))] 0 1 14 = true := by
    decide +kernel
  obtain ⟨x, y, ex, ey, st⟩ := LeaderDesign.step_spec _ _ _ _ s
  have hx : x = o2 := (Option.some.inj ex).symm
  have hy := (Option.some.inj ey).symm
  refine ⟨y, ?_, hx ▸ st⟩
  rw [placed_zero, hy]
  rfl

end AcceptsI

namespace AcceptsJ

open Check Free Clauses Margins Accepting

def p : PlacedGlider := headOf (cluster [.J])

found start : Nat × Int := startFor p

theorem start_ok : fits p start = true := by decide +kernel

def l : List PlacedGlider := input start

def inp : List PlacedGlider := l ++ cluster [.J]

found run : Check.Data := searchSlips inp 1500 ReadY.passedB

def o1 : PlacedGlider := Check.glider (run.out.getD 0 (.Ebar, 0, 0))

def o2 : PlacedGlider := Check.glider (run.out.getD 1 (.Ebar, 0, 0))

def b1 : PlacedGlider := Check.glider (run.out.getD 2 (.A, 0, 0))

def b2 : PlacedGlider := Check.glider (run.out.getD 3 (.A, 0, 0))

def b3 : PlacedGlider := Check.glider (run.out.getD 4 (.A, 0, 0))

def a : List PlacedGlider := [b1, b2, b3]

def out : List PlacedGlider := [o1, o2, b1, b2, b3]

theorem out_eq : run.out.map Check.glider = out := by
  have h : run.out = [run.out.getD 0 (.Ebar, 0, 0), run.out.getD 1 (.Ebar, 0, 0), run.out.getD 2 (.A, 0, 0),
      run.out.getD 3 (.A, 0, 0), run.out.getD 4 (.A, 0, 0)] := by decide +kernel
  conv => lhs; rw [h]
  rfl

theorem checked : meetingB inp run = true := by decide +kernel

theorem len : run.edges.length = run.T + 1 := by decide +kernel

theorem out_flies : Free.Flies out ∧ ∀ n, Free.Apart 0 (out.map (advanceN n)) :=
  flies_acc out (by decide +kernel)

theorem meets : Meeting run.T (edgeL run) (edgeR run) inp out := by
  have m := meeting_sound _ _ checked (by rw [out_eq]; exact out_flies.1) (by rw [out_eq]; exact out_flies.2)
  rwa [out_eq] at m

theorem across : Across (fun d q => Up d q 5) l (cluster [.J]) := by
  have h : upB (place start ReadY.a3) p 5 = true := by decide +kernel
  exact ⟨_, p, rfl, by rfl, up_of _ _ _ h⟩

theorem clear : Clear l (cluster [.J]) := by
  have g : gapsB 4 (period (place start ReadY.a3) p + 1) (place start ReadY.a3) p = true := by decide +kernel
  exact ⟨in_flies start (by decide +kernel), cluster_drop_flies [.J] (chainBlocks _ (by decide)) 0, _, p, rfl, by rfl,
    fun m hm => gaps_spec 4 _ _ p g m (Nat.lt_succ_of_le hm)⟩

theorem same_in : Same l ReadY.acc := ⟨0, start.1, start.2, rfl⟩

def shift : Nat × Int :=
  let n := (b1.t + 3 - ReadY.a1.t) % 3
  (n, b1.d - (advanceN n ReadY.a1).d)

theorem same_out : Same a ReadY.acc := by
  have e : a = input shift := by
    have e1 : b1 = place shift ReadY.a1 :=
      Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have e2 : b2 = place shift ReadY.a2 :=
      Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have e3 : b3 = place shift ReadY.a3 :=
      Meeting.glider_ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    show [b1, b2, b3] = [place shift ReadY.a1, place shift ReadY.a2, place shift ReadY.a3]
    rw [← e1, ← e2, ← e3]
  exact ⟨0, shift.1, shift.2, e⟩

theorem moving : MovingData o1 o2 :=
  ⟨by decide +kernel, by decide +kernel, up_of _ _ _ (by decide +kernel), over_of _ _ _ (by decide +kernel)⟩

theorem pair_ok : ∀ s, pairOne run (place start ReadY.a1) o1 s = true := by decide +kernel

theorem pair_behind : Clauses.PairBehind (edgeL run) run.T l (cluster [.J]) out :=
  pairBehind_of run _ o1 [place start ReadY.a2, place start ReadY.a3] (cluster [.J]) [o2, b1, b2, b3]
    meets.span len pair_ok

theorem over_component : OverAt p o1 false 2 := overAt_of _ _ _ _ (by decide +kernel)

theorem slot : -slotBound ≤ 15 * (o1.d - p.d) - 4 * ((o1.t : Int) - p.t - run.T) ∧
    15 * (o1.d - p.d) - 4 * ((o1.t : Int) - p.t - run.T) ≤ slotBound :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem up_at : UpAt (place start ReadY.a1) 0 false o1 run.T false 0 4 := upAt_of _ _ _ _ _ _ _ _ (by decide +kernel)

theorem up_out : Up o2 b1 0 := up_of _ _ _ (by decide +kernel)

def h0 (c : Block) : PlacedGlider := headOf (nextOf [.J] c)

theorem up_I : Across (fun x y => Up x y 5) a ((Clauses.placed 0 0 (Clauses.nextOf [.J] .I)).map (advanceN run.T)) := by
  have u : upB b3 (advanceN run.T (h0 .I)) 5 = true := by decide +kernel
  rw [placed_zero]
  exact ⟨b3, _, rfl, by rfl, up_of _ _ _ u⟩

theorem over_I : Clauses.NextOver [.J] .I 0 0 o2 1 run.T := by
  intro h hh
  rw [placed_zero] at hh
  have e : h = advanceN run.T (h0 .I) := (Option.some.inj hh).symm
  rw [e]
  exact over_of _ _ _ (by decide +kernel)

theorem up_J : Across (fun x y => Up x y 5) a ((Clauses.placed 0 0 (Clauses.nextOf [.J] .J)).map (advanceN run.T)) := by
  have u : upB b3 (advanceN run.T (h0 .J)) 5 = true := by decide +kernel
  rw [placed_zero]
  exact ⟨b3, _, rfl, by rfl, up_of _ _ _ u⟩

theorem over_J : Clauses.NextOver [.J] .J 0 0 o2 1 run.T := by
  intro h hh
  rw [placed_zero] at hh
  have e : h = advanceN run.T (h0 .J) := (Option.some.inj hh).symm
  rw [e]
  exact over_of _ _ _ (by decide +kernel)

theorem raw_K : AtRaw 3 a ((Clauses.placed 0 0 (Clauses.nextOf [.J] .K)).map (advanceN run.T)) := by
  have path : pathB (b3 :: ((nextOf [.J] .K).map (advanceN run.T)).take 4) 3 = true := by decide +kernel
  rw [placed_zero]
  exact ⟨b3, rfl, path_of _ _ path⟩

theorem read_K : Clauses.NextReadRaw [.J] .K 0 0 o2 14 run.T := by
  have s : LeaderDesign.stepB [o2, advanceN run.T ((nextOf [.J] .K).getD 3 (Check.glider (.Ebar, 0, 0)))] 0 1 14 = true := by
    decide +kernel
  obtain ⟨x, y, ex, ey, st⟩ := LeaderDesign.step_spec _ _ _ _ s
  have hx : x = o2 := (Option.some.inj ex).symm
  have hy := (Option.some.inj ey).symm
  refine ⟨y, ?_, hx ▸ st⟩
  rw [placed_zero, hy]
  rfl

theorem raw_L : AtRaw 0 a ((Clauses.placed 0 0 (Clauses.nextOf [.J] .L)).map (advanceN run.T)) := by
  have path : pathB (b3 :: ((nextOf [.J] .L).map (advanceN run.T)).take 4) 0 = true := by decide +kernel
  rw [placed_zero]
  exact ⟨b3, rfl, path_of _ _ path⟩

theorem read_L : Clauses.NextReadRaw [.J] .L 0 0 o2 14 run.T := by
  have s : LeaderDesign.stepB [o2, advanceN run.T ((nextOf [.J] .L).getD 3 (Check.glider (.Ebar, 0, 0)))] 0 1 14 = true := by
    decide +kernel
  obtain ⟨x, y, ex, ey, st⟩ := LeaderDesign.step_spec _ _ _ _ s
  have hx : x = o2 := (Option.some.inj ex).symm
  have hy := (Option.some.inj ey).symm
  refine ⟨y, ?_, hx ▸ st⟩
  rw [placed_zero, hy]
  rfl

end AcceptsJ

end Rule110
