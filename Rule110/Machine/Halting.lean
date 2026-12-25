import Rule110.Machine.TagSystem
import Rule110.Machine.CyclicTag

namespace Rule110

def TagSystem.run {Φ : Type} (T : TagSystem Φ) : Nat → List Φ → Option (List Φ)
  | 0, tape => some tape
  | n + 1, tape => match T.run n tape with
    | none => none
    | some t => T.step t

def TagSystem.HaltsFrom {Φ : Type} (T : TagSystem Φ) (tape : List Φ) : Prop := ∃ n, T.run n tape = none

def TagSystem.NoMoreAppendants {Φ : Type} (T : TagSystem Φ) (tape : List Φ) : Prop :=
  ∃ n t, T.run n tape = some t ∧
    ∀ k u x xs, n ≤ k → T.run k tape = some u → u = x :: xs → T.rule x = []

def CyclicTagSystem.run (C : CyclicTagSystem) : Nat → Nat × List Sym → Option (Nat × List Sym)
  | 0, st => some st
  | n + 1, (i, tape) => (C.step i tape).bind (C.run n)

def CyclicTagSystem.Exhausts (C : CyclicTagSystem) (tape : List Sym) : Prop := ∃ n, C.run n (0, tape) = none

theorem CyclicTagSystem.step_index_lt (C : CyclicTagSystem) (hL : 0 < C.appendants.length) {i j : Nat}
    {t u : List Sym} (h : C.step i t = some (j, u)) : j < C.appendants.length := by
  unfold CyclicTagSystem.step at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (obtain ⟨rfl, -⟩ := h; exact Nat.mod_lt _ hL)

theorem CyclicTagSystem.run_index_lt (C : CyclicTagSystem) (hL : 0 < C.appendants.length) :
    ∀ (n : Nat) {i j : Nat} {t u : List Sym}, i < C.appendants.length → C.run n (i, t) = some (j, u) →
      j < C.appendants.length
  | 0, _, _, _, _, hi, h => by simp only [CyclicTagSystem.run, Option.some.injEq, Prod.mk.injEq] at h; omega
  | n + 1, i, j, t, u, _, h => by
    simp only [CyclicTagSystem.run] at h
    cases hs : C.step i t with
    | none => rw [hs] at h; cases h
    | some st =>
      rw [hs] at h
      obtain ⟨i', t'⟩ := st
      exact C.run_index_lt hL n (C.step_index_lt hL hs) h

end Rule110
