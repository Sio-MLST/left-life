import Rule110.Fast.CollisionCheck

namespace Rule110

namespace CrossC2

open Check Free

def c : PlacedGlider := Check.glider (.C2, 0, 0)

def e : PlacedGlider := Check.glider (.Ebar, 0, 65)

found run : Check.Data := search [c, e] 600 (done [.Ebar, .C2])

def e' : PlacedGlider := Check.glider (run.out.getD 0 (.Ebar, 0, 0))

def c' : PlacedGlider := Check.glider (run.out.getD 1 (.C2, 0, 0))

theorem out_eq : run.out.map Check.glider = [e', c'] := by
  have h : run.out = [run.out.getD 0 (.Ebar, 0, 0), run.out.getD 1 (.C2, 0, 0)] := by decide +kernel
  conv => lhs; rw [h]
  rfl

theorem checked : meetingB [c, e] run = true := by decide +kernel

theorem meets : Meeting run.T (edgeL run) (edgeR run) [c, e] [e', c'] := by
  have w := out_wide (run.out.map Check.glider) (by rw [out_eq]; decide +kernel) (by rw [out_eq]; decide +kernel)
  have m := meeting_sound _ _ checked w.1 w.2
  rwa [out_eq] at m

theorem env : Envelope 7 run.T (edgeL run) (edgeR run) [c, e] [e', c'] :=
  envelope_of _ _ _ _ (by decide +kernel)

end CrossC2

open Check CrossC2 in
theorem cross_C2 :
    ∃ (c e e' c' : PlacedGlider) (T : Nat) (eL eR : Nat → Int),
      c.kind = .C2 ∧ e.kind = .Ebar ∧ Over c e 3 ∧ e'.kind = .Ebar ∧ c'.kind = .C2 ∧
      Clear [c] [e] ∧ Meeting T eL eR [c, e] [e', c'] ∧ OverAt e' c false 3 ∧ OverAt e c' true 0 ∧ Over e' c' 2 ∧
      Envelope 7 T eL eR [c, e] [e', c'] :=
  ⟨CrossC2.c, CrossC2.e, CrossC2.e', CrossC2.c', run.T, edgeL run, edgeR run,
    by decide +kernel, by decide +kernel, over_of _ _ _ (by decide +kernel), by decide +kernel, by decide +kernel,
    clear_single _ _ (by decide +kernel), meets, overAt_of _ _ _ _ (by decide +kernel),
    overAt_of _ _ _ _ (by decide +kernel), over_of _ _ _ (by decide +kernel), env⟩

namespace CrossA4

open Check Free

def a : PlacedGlider := Check.glider (.A4, 0, 0)

def e : PlacedGlider := Check.glider (.Ebar, 8, 92)

found run : Check.Data := search [a, e] 600 (done [.Ebar, .A4])

def e' : PlacedGlider := Check.glider (run.out.getD 0 (.Ebar, 0, 0))

def a' : PlacedGlider := Check.glider (run.out.getD 1 (.A4, 0, 0))

theorem out_eq : run.out.map Check.glider = [e', a'] := by
  have h : run.out = [run.out.getD 0 (.Ebar, 0, 0), run.out.getD 1 (.A4, 0, 0)] := by decide +kernel
  conv => lhs; rw [h]
  rfl

theorem checked : meetingB [a, e] run = true := by decide +kernel

theorem meets : Meeting run.T (edgeL run) (edgeR run) [a, e] [e', a'] := by
  have w := out_wide (run.out.map Check.glider) (by rw [out_eq]; decide +kernel) (by rw [out_eq]; decide +kernel)
  have m := meeting_sound _ _ checked w.1 w.2
  rwa [out_eq] at m

theorem env : Envelope 7 run.T (edgeL run) (edgeR run) [a, e] [e', a'] :=
  envelope_of _ _ _ _ (by decide +kernel)

end CrossA4

namespace Ossify

open Check Free

def a : PlacedGlider := Check.glider (.A4, 0, 0)

def e : PlacedGlider := Check.glider (.Ebar, 28, 102)

found run : Check.Data := search [a, e] 600 (done [.C2])

def c' : PlacedGlider := Check.glider (run.out.getD 0 (.C2, 0, 0))

theorem out_eq : run.out.map Check.glider = [c'] := by
  have h : run.out = [run.out.getD 0 (.C2, 0, 0)] := by decide +kernel
  conv => lhs; rw [h]
  rfl

theorem checked : meetingB [a, e] run = true := by decide +kernel

theorem meets : Meeting run.T (edgeL run) (edgeR run) [a, e] [c'] := by
  have w := out_wide (run.out.map Check.glider) (by rw [out_eq]; decide +kernel) (by rw [out_eq]; decide +kernel)
  have m := meeting_sound _ _ checked w.1 w.2
  rwa [out_eq] at m

theorem env : Envelope 7 run.T (edgeL run) (edgeR run) [a, e] [c'] :=
  envelope_of _ _ _ _ (by decide +kernel)

end Ossify

open Check in
theorem cross_A4 :
    ∃ (a e e' a' : PlacedGlider) (T : Nat) (eL eR : Nat → Int),
      a.kind = .A4 ∧ e.kind = .Ebar ∧ Up a e 0 ∧ e'.kind = .Ebar ∧ a'.kind = .A4 ∧
      Clear [a] [e] ∧ Meeting T eL eR [a, e] [e', a'] ∧ UpAt e' T false a 0 false 0 5 ∧ UpAt a' T true e 0 true 0 5 ∧
      Envelope 7 T eL eR [a, e] [e', a'] :=
  ⟨CrossA4.a, CrossA4.e, CrossA4.e', CrossA4.a', CrossA4.run.T, edgeL CrossA4.run, edgeR CrossA4.run,
    by decide +kernel, by decide +kernel, up_of _ _ _ (by decide +kernel), by decide +kernel, by decide +kernel,
    clear_single _ _ (by decide +kernel), CrossA4.meets, upAt_of _ _ _ _ _ _ _ _ (by decide +kernel),
    upAt_of _ _ _ _ _ _ _ _ (by decide +kernel), CrossA4.env⟩

open Check in
theorem ossify :
    ∃ (a e c' : PlacedGlider) (T : Nat) (eL eR : Nat → Int),
      a.kind = .A4 ∧ e.kind = .Ebar ∧ Up a e 5 ∧ c'.kind = .C2 ∧ Clear [a] [e] ∧ Meeting T eL eR [a, e] [c'] ∧ OverAt e c' true 0 ∧
      Envelope 7 T eL eR [a, e] [c'] :=
  ⟨Ossify.a, Ossify.e, Ossify.c', Ossify.run.T, edgeL Ossify.run, edgeR Ossify.run,
    by decide +kernel, by decide +kernel, up_of _ _ _ (by decide +kernel), by decide +kernel,
    clear_single _ _ (by decide +kernel), Ossify.meets, overAt_of _ _ _ _ (by decide +kernel), Ossify.env⟩

end Rule110
