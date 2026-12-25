import Rule110.Machine.TuringMachine

namespace Rule110

structure TagSystem (Φ : Type) where
  deletion : Nat
  rule : Φ → List Φ

inductive SymKind (t : Nat) | tm (σ : Fin t) | leftMarker | rightMarker

def symKind (t : Nat) (j : Fin (t + 2)) : SymKind t :=
  if h : j.val < t then .tm ⟨j.val, h⟩ else if j.val = t then .leftMarker else .rightMarker

inductive Phi (m s : Nat)
  | H (i : Fin m) | L (i : Fin m) | R (i : Fin m) | Rstar (i : Fin m)
  | Hσ (i : Fin m) (j : Fin s) | Lσ (i : Fin m) (j : Fin s) | Rσ (i : Fin m) (j : Fin s)
  deriving DecidableEq

def weightedSum (s : Nat) (xs : List Nat) (k0 : Nat) : Nat :=
  (xs.zipIdx.map (fun (p : Nat × Nat) => (s - p.1) * s ^ (k0 + p.2))).foldl (· + ·) 0

def TMConfig.aIdx {M : TM} (cfg : TMConfig M) : List Nat := cfg.a.reverse.map idx
def TMConfig.bIdx {M : TM} (cfg : TMConfig M) : List Nat := cfg.b.reverse.map idx
def TMConfig.dIdx {M : TM} (cfg : TMConfig M) : List Nat := cfg.d.map idx
def TMConfig.eIdx {M : TM} (cfg : TMConfig M) : List Nat := cfg.e.map idx

open Phi in
def tagRule (M : TM) (cfg : TMConfig M) : Phi M.m (M.t + 2) → List (Phi M.m (M.t + 2))
  | H i => (List.finRange (M.t + 2)).map (fun j => Hσ i j)
  | L i => (List.finRange (M.t + 2)).map (fun j => Lσ i j)
  | R i => (List.finRange (M.t + 2)).map (fun j => Rσ i j)
  | Rstar i => List.replicate (M.t + 2) (R i)
  | Hσ i j =>
      let s := M.t + 2
      match symKind M.t j with
      | .tm σ =>
          match M.Δ i σ with
          | .left  => List.replicate (s * (s - idx (M.Υ i σ))) (Rstar (M.Γ i σ)) ++ List.replicate (idx j) (H (M.Γ i σ))
          | .right => List.replicate (idx j) (H (M.Γ i σ)) ++ List.replicate (s * (s - idx (M.Υ i σ))) (L (M.Γ i σ))
          | .halt  => []
      | .leftMarker =>
          List.replicate (M.t + 1 + s - cfg.aIdx.headD 1) (H i)
            ++ List.replicate (s ^ cfg.a.length + weightedSum s (cfg.aIdx.drop 1) 1) (L i)
      | .rightMarker =>
          List.replicate (weightedSum s (cfg.eIdx.drop 1) 1) (Rstar i)
            ++ List.replicate (M.t + 2 + s - cfg.eIdx.headD 1) (H i)
  | Lσ i j =>
      let s := M.t + 2
      match symKind M.t j with
      | .tm σ =>
          match M.Δ i σ with
          | .left  => [L (M.Γ i σ)]
          | .right => List.replicate (s ^ 2) (L (M.Γ i σ))
          | .halt  => []
      | _ => List.replicate s (L i)
  | Rσ i j =>
      let s := M.t + 2
      match symKind M.t j with
      | .tm σ =>
          match M.Δ i σ with
          | .left  => List.replicate (s ^ 2) (R (M.Γ i σ))
          | .right => [R (M.Γ i σ)]
          | .halt  => []
      | _ => List.replicate s (R i)

def tagOfTM (M : TM) (cfg : TMConfig M) : TagSystem (Phi M.m (M.t + 2)) :=
  { deletion := M.t + 2, rule := tagRule M cfg }

def tagTape (M : TM) (cfg : TMConfig M) : List (Phi M.m (M.t + 2)) :=
  let s := M.t + 2
  List.replicate (1 + s - idx cfg.c) (Phi.H cfg.γ)
    ++ List.replicate (s ^ (cfg.b.length + 1) + weightedSum s cfg.bIdx 1) (Phi.L cfg.γ)
    ++ List.replicate (weightedSum s cfg.dIdx 1) (Phi.R cfg.γ)

def TagSystem.step {Φ : Type} (T : TagSystem Φ) : List Φ → Option (List Φ)
  | [] => none
  | x :: xs => if T.deletion ≤ xs.length + 1 then some (xs.drop (T.deletion - 1) ++ T.rule x) else none

end Rule110
