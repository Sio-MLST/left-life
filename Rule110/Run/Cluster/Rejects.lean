import Rule110.Run.Cluster.Prepare
import Rule110.Run.Cluster.Design

namespace Rule110

namespace RejectsI

open Check Free Clauses Margins

def p : PlacedGlider := headOf (cluster [.I])

found startCode : Check.Code := rejStart p

def a : PlacedGlider := Check.glider startCode

theorem start_ok : rejFits p startCode = true := by decide +kernel

def inp : List PlacedGlider := a :: cluster [.I]

found run : Check.Data := search inp 1500 (done [.A3])

def a' : PlacedGlider := Check.glider (run.out.getD 0 (.A3, 0, 0))

theorem out_eq : run.out.map Check.glider = [a'] := by
  have h : run.out = [run.out.getD 0 (.A3, 0, 0)] := by decide +kernel
  conv => lhs; rw [h]
  rfl

theorem checked : meetingB inp run = true := by decide +kernel

theorem meets : Meeting run.T (edgeL run) (edgeR run) inp [a'] := by
  have m := meeting_sound _ _ checked (by rw [out_eq]; exact flies_single a')
    (by rw [out_eq]; exact fun _ => trivial)
  rwa [out_eq] at m

theorem len : run.edges.length = run.T + 1 := by decide +kernel

def h0 (c : Block) : PlacedGlider := headOf (nextOf [.I] c)

found runI : Check.Data := Hand.follow run.T a' (nextOf [.I] .I)

theorem hands_I : ∃ l, l.map (advanceN run.T) = [a'] ∧ Clauses.HandsOver inp l (Clauses.placed 0 0 (Clauses.nextOf [.I] .I)) := by
  have ok : Hand.handB inp (nextOf [.I] .I) run.T a' runI = true := by decide +kernel
  rw [placed_zero]
  exact Hand.hands_checked meets runI ok

found runJ : Check.Data := Hand.follow run.T a' (nextOf [.I] .J)

theorem hands_J : ∃ l, l.map (advanceN run.T) = [a'] ∧ Clauses.HandsOver inp l (Clauses.placed 0 0 (Clauses.nextOf [.I] .J)) := by
  have ok : Hand.handB inp (nextOf [.I] .J) run.T a' runJ = true := by decide +kernel
  rw [placed_zero]
  exact Hand.hands_checked meets runJ ok

found runK : Check.Data := Prep.followLong run.T a' (nextOf [.I] .K)

theorem hands_K : ∃ l, l.map (advanceN run.T) = [a'] ∧ Clauses.HandsOver inp l (Clauses.placed 0 0 (Clauses.nextOf [.I] .K)) := by
  have ok : Prep.handB inp (nextOf [.I] .K) run.T a' runK = true := by decide +kernel
  rw [placed_zero]
  exact Prep.hands_checked meets runK ok

found runL : Check.Data := Prep.followShort run.T a' (nextOf [.I] .L)

theorem hands_L : ∃ l, l.map (advanceN run.T) = [a'] ∧ Clauses.HandsOver inp l (Clauses.placed 0 0 (Clauses.nextOf [.I] .L)) := by
  have ok : Prep.handB inp (nextOf [.I] .L) run.T a' runL = true := by decide +kernel
  rw [placed_zero]
  exact Prep.hands_checked meets runL ok

theorem short_step : ∃ o o3, (runL.out.map Check.glider)[0]? = some o ∧ (runL.out.map Check.glider)[3]? = some o3 ∧
    ColStep o o3 3 :=
  LeaderDesign.step_spec _ 0 3 3 (by decide +kernel)

theorem hands_over : ∀ c, c ∈ [Block.I, Block.J, Block.K, Block.L] →
    ∃ a0, a0.map (advanceN run.T) = [a'] ∧ Clauses.HandsOver inp a0 (Clauses.placed 0 0 (Clauses.nextOf [.I] c)) := by
  intro c hc
  rcases List.mem_cons.mp hc with e | hc
  · rw [e]
    exact hands_I
  rcases List.mem_cons.mp hc with e | hc
  · rw [e]
    exact hands_J
  rcases List.mem_cons.mp hc with e | hc
  · rw [e]
    exact hands_K
  rw [List.mem_singleton.mp hc]
  exact hands_L

theorem next_I : NextAt (Across fun x y => Up x y 2) [.I] .I 0 0 (edgeR run) inp run.T [a'] :=
  nextAt_of run inp [a'] a' (h0 .I) [.I] .I 2 rfl (by rfl) (by decide +kernel) (hands_over _ (by decide))

theorem next_J : NextAt (Across fun x y => Up x y 2) [.I] .J 0 0 (edgeR run) inp run.T [a'] :=
  nextAt_of run inp [a'] a' (h0 .J) [.I] .J 2 rfl (by rfl) (by decide +kernel) (hands_over _ (by decide))

theorem raw_K : NextAt (AtRaw 0) [.I] .K 0 0 (edgeR run) inp run.T [a'] :=
  rawAt_of run inp a' [.I] .K 0 (by decide +kernel) (hands_over _ (by decide))

theorem raw_L : NextAt (AtRaw 3) [.I] .L 0 0 (edgeR run) inp run.T [a'] :=
  rawAt_of run inp a' [.I] .L 3 (by decide +kernel) (hands_over _ (by decide))

theorem next_met : Clauses.NextMet [.I] [.I, .J] 2 0 3 0 0 (edgeR run) inp run.T [a'] := by
  refine ⟨fun c hc => ?_, fun _ => raw_K, fun _ => raw_L⟩
  rcases List.mem_cons.mp hc with e | hc
  · rw [e]
    exact next_I
  · rw [List.mem_singleton.mp hc]
    exact next_J

end RejectsI

open RejectsI Margins Check in
theorem rejects_I : Clauses.Rejects .I 5 [RejectsI.a] :=
  rejects_of .I (chainBlock _ (by decide)) run a a' p 5 (by rfl) (by decide +kernel) (by decide +kernel) meets len
    (by decide +kernel) (by decide +kernel) (by decide +kernel) next_met
    (upAt_of _ _ _ _ _ _ _ _ (by decide +kernel))

end Rule110
