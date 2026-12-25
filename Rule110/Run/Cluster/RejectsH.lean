import Rule110.Run.Cluster.Handover

namespace Rule110

namespace RejectsH

open Check Free Clauses Margins

def p : PlacedGlider := headOf (cluster [.H])

found startCode : Check.Code := rejStart p

def a : PlacedGlider := Check.glider startCode

theorem start_ok : rejFits p startCode = true := by decide +kernel

def inp : List PlacedGlider := a :: cluster [.H]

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

def h0 (c : Block) : PlacedGlider := headOf (nextOf [.H] c)

found runI : Check.Data := Hand.follow run.T a' (nextOf [.H] .I)

theorem hands_I : ∃ l, l.map (advanceN run.T) = [a'] ∧ Clauses.HandsOver inp l (Clauses.placed 0 0 (Clauses.nextOf [.H] .I)) := by
  have ok : Hand.handB inp (nextOf [.H] .I) run.T a' runI = true := by decide +kernel
  rw [placed_zero]
  exact Hand.hands_checked meets runI ok

found runJ : Check.Data := Hand.follow run.T a' (nextOf [.H] .J)

theorem hands_J : ∃ l, l.map (advanceN run.T) = [a'] ∧ Clauses.HandsOver inp l (Clauses.placed 0 0 (Clauses.nextOf [.H] .J)) := by
  have ok : Hand.handB inp (nextOf [.H] .J) run.T a' runJ = true := by decide +kernel
  rw [placed_zero]
  exact Hand.hands_checked meets runJ ok

theorem hands_over : ∀ c, c ∈ [Block.I, Block.J] →
    ∃ a0, a0.map (advanceN run.T) = [a'] ∧ Clauses.HandsOver inp a0 (Clauses.placed 0 0 (Clauses.nextOf [.H] c)) := by
  intro c hc
  rcases List.mem_cons.mp hc with e | hc
  · rw [e]
    exact hands_I
  rw [List.mem_singleton.mp hc]
  exact hands_J

theorem next_I : NextAt (Across fun x y => Up x y 2) [.H] .I 0 0 (edgeR run) inp run.T [a'] :=
  nextAt_of run inp [a'] a' (h0 .I) [.H] .I 2 rfl (by rfl) (by decide +kernel) (hands_over _ (by decide))

theorem next_J : NextAt (Across fun x y => Up x y 2) [.H] .J 0 0 (edgeR run) inp run.T [a'] :=
  nextAt_of run inp [a'] a' (h0 .J) [.H] .J 2 rfl (by rfl) (by decide +kernel) (hands_over _ (by decide))

theorem next_met : Clauses.NextMet [.H] [.I, .J] 2 0 3 0 0 (edgeR run) inp run.T [a'] := by
  refine ⟨fun c hc => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  rcases List.mem_cons.mp hc with e | hc
  · rw [e]
    exact next_I
  · rw [List.mem_singleton.mp hc]
    exact next_J

end RejectsH

open RejectsH Margins Check in
theorem rejects_H : Clauses.Rejects .H 1 [RejectsH.a] :=
  rejects_of .H (chainBlock _ (by decide)) run a a' p 1 (by rfl) (by decide +kernel) (by decide +kernel) meets len
    (by decide +kernel) (by decide +kernel) (by decide +kernel) next_met
    (upAt_of _ _ _ _ _ _ _ _ (by decide +kernel))

end Rule110
