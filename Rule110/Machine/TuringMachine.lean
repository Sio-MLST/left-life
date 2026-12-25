import Rule110.Claim

namespace Rule110

def idx {n : Nat} (j : Fin n) : Nat := j.val + 1

inductive Move | left | right | halt
  deriving DecidableEq

structure TM where
  m : Nat
  t : Nat
  Υ : Fin m → Fin t → Fin t
  Δ : Fin m → Fin t → Move
  Γ : Fin m → Fin t → Fin m

structure TMConfig (M : TM) where
  γ : Fin M.m
  a : List (Fin M.t)
  b : List (Fin M.t)
  c : Fin M.t
  d : List (Fin M.t)
  e : List (Fin M.t)
  a_nonempty : a ≠ []
  e_nonempty : e ≠ []

def TMConfig.cell {M : TM} (cfg : TMConfig M) (i : Int) : Fin M.t :=
  if i = 0 then cfg.c
  else if 0 < i then
    let k := i.toNat - 1
    if k < cfg.d.length then cfg.d.getD k cfg.c
    else cfg.e.getD ((k - cfg.d.length) % cfg.e.length) cfg.c
  else
    let k := (-i).toNat - 1
    if k < cfg.b.length then cfg.b.reverse.getD k cfg.c
    else cfg.a.reverse.getD ((k - cfg.b.length) % cfg.a.length) cfg.c

def TM.step (M : TM) : Fin M.m × Int × (Int → Fin M.t) → Option (Fin M.m × Int × (Int → Fin M.t))
  | (q, h, tape) =>
      let g := tape h
      match M.Δ q g with
      | .halt  => none
      | .left  => some (M.Γ q g, h - 1, fun i => if i = h then M.Υ q g else tape i)
      | .right => some (M.Γ q g, h + 1, fun i => if i = h then M.Υ q g else tape i)

def TM.run (M : TM) : Nat → Fin M.m × Int × (Int → Fin M.t) → Option (Fin M.m × Int × (Int → Fin M.t))
  | 0, s => some s
  | n + 1, s => (M.run n s).bind M.step

def TMConfig.Halts {M : TM} (cfg : TMConfig M) : Prop :=
  ∃ n s, M.run n (cfg.γ, 0, cfg.cell) = some s ∧ M.step s = none

end Rule110
