import Rule110.Machine.TuringMachine

namespace Rule110

namespace TuringMachine

variable (M : TuringMachine)

def toTM : TM where
  m := M.lastState + 1
  t := M.lastSymbol + 1
  Υ q a := match M.rule q a with | none => a | some (b, _, _) => b
  Δ q a := match M.rule q a with | none => .halt | some (_, .left, _) => .left | some (_, .right, _) => .right
  Γ q a := match M.rule q a with | none => q | some (_, _, q') => q'

def toConfig (input : List M.Symbol) : TMConfig M.toTM where
  γ := (0 : M.State)
  a := [(0 : M.Symbol)]
  b := []
  c := input.getD 0 (0 : M.Symbol)
  d := input.drop 1
  e := [(0 : M.Symbol)]
  a_nonempty := by simp
  e_nonempty := by simp

def Configuration.toState {M : TuringMachine} (c : M.Configuration) :
    Fin M.toTM.m × Int × (Int → Fin M.toTM.t) := (c.state, c.head, c.tape)

theorem step_toState (c : M.Configuration) :
    M.toTM.step c.toState = (M.next c).map Configuration.toState := by
  obtain ⟨q, h, tape⟩ := c
  simp only [TM.step, next, Configuration.toState, toTM]
  rcases M.rule q (tape h) with _ | ⟨b, _ | _, q'⟩ <;> rfl

theorem run_toState (c : M.Configuration) (n : Nat) :
    M.toTM.run n c.toState = (M.run n c).map Configuration.toState := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [TM.run, run, ih]
    cases M.run n c with
    | none => rfl
    | some d => exact M.step_toState d

theorem blank_tails {n : Nat} (input : List (Fin (n + 1))) (i : Int) :
    (if i = 0 then input.getD 0 0
      else if 0 < i then
        if i.toNat - 1 < (input.drop 1).length then (input.drop 1).getD (i.toNat - 1) (input.getD 0 0)
        else [(0 : Fin (n + 1))].getD ((i.toNat - 1 - (input.drop 1).length) % 1) (input.getD 0 0)
      else [(0 : Fin (n + 1))].getD (((-i).toNat - 1 - 0) % 1) (input.getD 0 0)) =
    if i < 0 then 0 else input.getD i.toNat 0 := by
  by_cases h0 : i = 0
  · subst h0; simp
  by_cases hp : 0 < i
  · have hn : ¬ i < 0 := by omega
    have hk : 1 + (i.toNat - 1) = i.toNat := by omega
    rw [ite_eq_right h0, ite_eq_left hp, ite_eq_right hn]
    by_cases hlt : i.toNat - 1 < (input.drop 1).length
    · rw [ite_eq_left hlt]
      simp only [List.length_drop] at hlt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, hk]
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
    · rw [ite_eq_right hlt]
      simp only [List.length_drop] at hlt
      rw [List.getD_eq_getElem?_getD (l := input) (i := i.toNat), List.getElem?_eq_none (by omega)]
      simp [Nat.mod_one]
  · have hn : i < 0 := by omega
    rw [ite_eq_right h0, ite_eq_right hp, ite_eq_left hn]
    simp [Nat.mod_one]

theorem cell_toConfig (input : List M.Symbol) : (M.toConfig input).cell = (M.start input).tape := by
  funext i
  exact blank_tails input i

theorem halts_iff (input : List M.Symbol) : M.Halts input ↔ (M.toConfig input).Halts := by
  have hs : ((M.toConfig input).γ, (0 : Int), (M.toConfig input).cell) = (M.start input).toState := by
    rw [cell_toConfig]; rfl
  unfold TMConfig.Halts Halts
  simp only [hs, run_toState]
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => cases hn
    | succ n ih =>
      cases hr : M.run n (M.start input) with
      | none => exact ih hr
      | some c =>
        refine ⟨n, c.toState, by rw [hr]; rfl, ?_⟩
        rw [step_toState]
        simp only [run, hr, Option.bind_some] at hn
        rw [hn]; rfl
  · rintro ⟨n, s, hr, hstop⟩
    refine ⟨n + 1, ?_⟩
    cases h : M.run n (M.start input) with
    | none => rw [h] at hr; cases hr
    | some c =>
      rw [h] at hr
      simp only [Option.map_some, Option.some.injEq] at hr
      subst hr
      rw [step_toState] at hstop
      simp only [run, h, Option.bind_some]
      simpa using hstop

end TuringMachine

end Rule110
