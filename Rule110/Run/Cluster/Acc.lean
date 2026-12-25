import Rule110.Run.Cluster.Inputs
import Rule110.Fast.CollisionCheckSlips

namespace Rule110

open Check Free Margins in
def accFlightB : List PlacedGlider → Bool
  | [i1, i2, a1, a2, a3] =>
    decide (i1.kind = .Ebar) && decide (i2.kind = .Ebar) && decide (a1.kind = .A) && decide (a2.kind = .A) &&
      decide (a3.kind = .A) && joinedB [i1, i2, a1, a2, a3] && meetsB i1.kind.returns.T i1 i2 &&
      meetsB a1.kind.returns.T a1 a2 && meetsB a2.kind.returns.T a2 a3 && wideningB [i2, a1] && wideningB [i1, a1] &&
      wideningB [i2, a2] && sepPeriodB a1 a3
  | _ => false

open Check Free Margins in
theorem flies_acc : ∀ out : List PlacedGlider, accFlightB out = true →
    Free.Flies out ∧ ∀ n, Free.Apart 0 (out.map (advanceN n))
  | [i1, i2, a1, a2, a3], h => by
    simp only [accFlightB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, u1⟩, u2⟩, u3⟩, joined⟩, m12⟩, m34⟩, m45⟩, w21⟩, w11⟩, w22⟩, s13⟩ := h
    have j : Free.Joined [i1, i2, a1, a2, a3] := joined_spec _ joined
    have s1 := steps_same i1 i2 (k2.trans k1.symm) j.1 m12
    have s2 := steps_wide i2 a1 j.2.1 w21
    have s3 := steps_same a1 a2 (u2.trans u1.symm) j.2.2.1 m34
    have s4 := steps_same a2 a3 (u3.trans u2.symm) j.2.2.2.1 m45
    have al : Free.Always [i1, i2, a1, a2, a3] := ⟨s1, s2, s3, s4, trivial⟩
    have t1 := sep_wide i1 a1 w11
    have t2 := sep_wide i2 a2 w22
    have t3 := sep_same a1 a3 (u3.trans u1.symm) s13
    have seps : ∀ m, Free.Seps ([i1, i2, a1, a2, a3].map (advanceN m)) := fun m => ⟨t1 m, t2 m, t3 m, trivial⟩
    refine ⟨Free.flies_of_always _ _ j al seps, fun n => ?_⟩
    exact ⟨by have := (s1 n).1.1; omega, by have := (s2 n).1.1; omega, by have := (s3 n).1.1; omega,
      by have := (s4 n).1.1; omega, trivial⟩
  | [], h => Bool.noConfusion h
  | [_], h => Bool.noConfusion h
  | [_, _], h => Bool.noConfusion h
  | [_, _, _], h => Bool.noConfusion h
  | [_, _, _, _], h => Bool.noConfusion h
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h => Bool.noConfusion h

namespace ReadY

open Check Free Clauses Margins

theorem c4_ok : joinedB [c4, p] = true ∧ overB c4 p 1 = true := by
  set_option maxRecDepth 100000 in decide +kernel

def inp : List PlacedGlider := l ++ cluster [.G]

def passedB (gs : List PlacedGlider) : Bool :=
  match gs with
  | [_, y, u, _, _] => (gs.map (·.kind) == [.Ebar, .Ebar, .A, .A, .A]) && joinedB gs && wideningB [y, u]
  | _ => false

found run : Check.Data := searchSlips inp 1500 passedB

def i1 : PlacedGlider := Check.glider (run.out.getD 0 (.Ebar, 0, 0))

def i2 : PlacedGlider := Check.glider (run.out.getD 1 (.Ebar, 0, 0))

def a1 : PlacedGlider := Check.glider (run.out.getD 2 (.A, 0, 0))

def a2 : PlacedGlider := Check.glider (run.out.getD 3 (.A, 0, 0))

def a3 : PlacedGlider := Check.glider (run.out.getD 4 (.A, 0, 0))

def acc : List PlacedGlider := [a1, a2, a3]

def out : List PlacedGlider := [i1, i2, a1, a2, a3]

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

end ReadY

end Rule110
