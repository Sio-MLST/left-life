import Rule110.Ether.Phases
import Rule110.Ether.Kinds
import Rule110.Fast.Memo

namespace Rule110

theorem placeRow_single (P Q s : Int) (c n : Nat) :
    placeRow P [(s, c, n, Q)] = shiftRow (gliderRow c n (P + s) (Q + s)) s := by
  funext i
  simp only [placeRow, etherAt, shiftRow, gliderRow]
  by_cases h1 : i < s
  · simp [h1, show i - s < 0 by omega]; congr 1; omega
  · by_cases h2 : i < s + n
    · simp [h1, h2, show ¬ i - s < 0 by omega, show i - s < (n : Int) by omega]
    · simp [h1, h2, show ¬ i - s < 0 by omega, show ¬ i - s < (n : Int) by omega]; congr 1; omega

structure GDef where
  core : Nat
  k : Nat
  pl : Int
  pr : Int
  T : Nat
  tab : List (Int × Nat × Nat)
  deriving Inhabited

namespace GDef

def rowAt (g : GDef) (t : Nat) : Row :=
  let e := g.tab[t]!
  placeRow (g.pl + 4 * (t : Int)) [(e.1, e.2.1, e.2.2, g.pr + 4 * (t : Int))]

def ok0At (g : GDef) (e : Int × Nat × Nat) : Bool :=
  phaseCheck g.core g.k g.pl g.pr 0 e.1 e.2.1 e.2.2 (min 0 e.1) (max (g.k : Int) (e.1 + e.2.2)) 0

def okStepAt (g : GDef) (t : Nat) (e e' : Int × Nat × Nat) : Bool :=
  phaseCheck e.2.1 e.2.2 (g.pl + 4 * t + e.1) (g.pr + 4 * t + e.1) 1 (e'.1 - e.1) e'.2.1 e'.2.2
    (min 0 (e'.1 - e.1)) (max (e.2.2 : Int) (e'.1 - e.1 + e'.2.2)) 2

def ok0 (g : GDef) : Bool :=
  match g.tab[0]? with
  | some e => g.ok0At e
  | none => false

def okStep (g : GDef) (t : Nat) : Bool :=
  match g.tab[t]?, g.tab[t + 1]? with
  | some e, some e' => g.okStepAt t e e'
  | _, _ => false

def allOk (g : GDef) : Bool := g.ok0 && (List.range (g.T - 1)).all g.okStep

theorem tab_bang {l : List (Int × Nat × Nat)} {t : Nat} {e : Int × Nat × Nat} (h : l[t]? = some e) : l[t]! = e := by
  rw [List.getElem!_eq_getElem?_getD, h]; rfl

theorem phase (g : GDef) (h : g.allOk = true) (t : Nat) (ht : t < g.T) :
    evolve t (gliderRow g.core g.k g.pl g.pr) = g.rowAt t := by
  simp only [allOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨h0, hs⟩ := h
  induction t with
  | zero =>
    cases he : g.tab[0]? with
    | none => simp [ok0, he] at h0
    | some e =>
      simp only [ok0, he, ok0At] at h0
      simp only [rowAt, tab_bang he]
      exact evolve_gliderRow_placed _ _ _ _ 0 _ _ _ _ _ 0 (by omega) (by omega) (by omega) (by omega) (by omega) h0
  | succ t ih =>
    rw [show evolve (t + 1) (gliderRow g.core g.k g.pl g.pr) = evolve 1 (evolve t (gliderRow g.core g.k g.pl g.pr)) by
      rw [Nat.add_comm, evolve_add], ih (by omega)]
    have h1 := hs t (by omega)
    cases he : g.tab[t]? with
    | none => simp [okStep, he] at h1
    | some e =>
    cases he' : g.tab[t + 1]? with
    | none => simp [okStep, he, he'] at h1
    | some e' =>
    simp only [okStep, he, he', okStepAt] at h1
    simp only [rowAt, tab_bang he, tab_bang he']
    rw [placeRow_single, evolve_shift,
      evolve_gliderRow_placed _ _ _ _ 1 _ _ _ _ _ 2 (by omega) (by omega) (by omega) (by omega) (by omega) h1,
      placeRow_single, placeRow_single]
    funext i; simp only [shiftRow]; congr 1 <;> push_cast <;> omega

end GDef



def etherFast (ph : Int) (n : Nat) : Nat := (rep14 etherNat (n / 14 + 2) >>> (ph % 14).toNat) % 2 ^ n

def placeFast (P : Int) (s : Int) (c k : Nat) (Q a : Int) (n : Nat) : Nat :=
  let m := (s - a).toNat
  etherFast (a + P) m ||| (c <<< m) ||| (etherFast (s + k + Q) (n - m - k) <<< (m + k))

def trimCore (w : Nat) (P Q a : Int) (n : Nat) : Int × Nat × Nat :=
  let dl := (w ^^^ etherFast (a + P) n) % 2 ^ n
  let dr := (w ^^^ etherFast (a + Q) n) % 2 ^ n
  let lo := ((List.range n).find? fun j => dl.testBit j).getD n
  let hi := if dr = 0 then lo else Nat.log2 dr + 1
  if lo < hi then (a + lo, (w >>> lo) % 2 ^ (hi - lo), hi - lo) else (a + hi, 0, 0)

def nextEntry (pl pr : Int) (t : Nat) (e : Int × Nat × Nat) : Int × Nat × Nat :=
  let P := pl + 4 * (t : Int); let Q := pr + 4 * (t : Int)
  let a := e.1 - 3; let n := e.2.2 + 6
  let w := bitStep (n + 2) (placeFast P e.1 e.2.1 e.2.2 Q (a - 1) (n + 2))
  trimCore ((w >>> 1) % 2 ^ n) (P + 4) (Q + 4) a n

def phaseTable (core k : Nat) (pl pr : Int) (T : Nat) : List (Int × Nat × Nat) :=
  let e0 := trimCore (placeFast pl 0 core k pr (-3) (k + 6)) pl pr (-3) (k + 6)
  ((List.range T).foldl (fun (acc : List (Int × Nat × Nat) × (Int × Nat × Nat)) t =>
    (acc.1 ++ [acc.2], nextEntry pl pr t acc.2)) ([], e0)).1

def GDef.ofRow (core k : Nat) (pl pr : Int) (T : Nat) : GDef := ⟨core, k, pl, pr, T, phaseTable core k pl pr T⟩

memo tabA : List (Int × Nat × Nat) := phaseTable GliderKind.A.word.core GliderKind.A.word.k GliderKind.A.word.pl GliderKind.A.word.pr GliderKind.A.returns.T

memo tabA2 : List (Int × Nat × Nat) := phaseTable GliderKind.A2.word.core GliderKind.A2.word.k GliderKind.A2.word.pl GliderKind.A2.word.pr GliderKind.A2.returns.T

memo tabA3 : List (Int × Nat × Nat) := phaseTable GliderKind.A3.word.core GliderKind.A3.word.k GliderKind.A3.word.pl GliderKind.A3.word.pr GliderKind.A3.returns.T

memo tabA4 : List (Int × Nat × Nat) := phaseTable GliderKind.A4.word.core GliderKind.A4.word.k GliderKind.A4.word.pl GliderKind.A4.word.pr GliderKind.A4.returns.T

memo tabB : List (Int × Nat × Nat) := phaseTable GliderKind.B.word.core GliderKind.B.word.k GliderKind.B.word.pl GliderKind.B.word.pr GliderKind.B.returns.T

memo tabBbar : List (Int × Nat × Nat) := phaseTable GliderKind.Bbar.word.core GliderKind.Bbar.word.k GliderKind.Bbar.word.pl GliderKind.Bbar.word.pr GliderKind.Bbar.returns.T

memo tabC1 : List (Int × Nat × Nat) := phaseTable GliderKind.C1.word.core GliderKind.C1.word.k GliderKind.C1.word.pl GliderKind.C1.word.pr GliderKind.C1.returns.T

memo tabC2 : List (Int × Nat × Nat) := phaseTable GliderKind.C2.word.core GliderKind.C2.word.k GliderKind.C2.word.pl GliderKind.C2.word.pr GliderKind.C2.returns.T

memo tabC3 : List (Int × Nat × Nat) := phaseTable GliderKind.C3.word.core GliderKind.C3.word.k GliderKind.C3.word.pl GliderKind.C3.word.pr GliderKind.C3.returns.T

memo tabD1 : List (Int × Nat × Nat) := phaseTable GliderKind.D1.word.core GliderKind.D1.word.k GliderKind.D1.word.pl GliderKind.D1.word.pr GliderKind.D1.returns.T

memo tabD2 : List (Int × Nat × Nat) := phaseTable GliderKind.D2.word.core GliderKind.D2.word.k GliderKind.D2.word.pl GliderKind.D2.word.pr GliderKind.D2.returns.T

memo tabE : List (Int × Nat × Nat) := phaseTable GliderKind.E.word.core GliderKind.E.word.k GliderKind.E.word.pl GliderKind.E.word.pr GliderKind.E.returns.T

memo tabE2 : List (Int × Nat × Nat) := phaseTable GliderKind.E2.word.core GliderKind.E2.word.k GliderKind.E2.word.pl GliderKind.E2.word.pr GliderKind.E2.returns.T

memo tabE4 : List (Int × Nat × Nat) := phaseTable GliderKind.E4.word.core GliderKind.E4.word.k GliderKind.E4.word.pl GliderKind.E4.word.pr GliderKind.E4.returns.T

memo tabE5 : List (Int × Nat × Nat) := phaseTable GliderKind.E5.word.core GliderKind.E5.word.k GliderKind.E5.word.pl GliderKind.E5.word.pr GliderKind.E5.returns.T

memo tabEbar : List (Int × Nat × Nat) := phaseTable GliderKind.Ebar.word.core GliderKind.Ebar.word.k GliderKind.Ebar.word.pl GliderKind.Ebar.word.pr GliderKind.Ebar.returns.T

memo tabF : List (Int × Nat × Nat) := phaseTable GliderKind.F.word.core GliderKind.F.word.k GliderKind.F.word.pl GliderKind.F.word.pr GliderKind.F.returns.T

memo tabG : List (Int × Nat × Nat) := phaseTable GliderKind.G.word.core GliderKind.G.word.k GliderKind.G.word.pl GliderKind.G.word.pr GliderKind.G.returns.T

def GliderKind.tab : GliderKind → List (Int × Nat × Nat)
  | .A => tabA
  | .A2 => tabA2
  | .A3 => tabA3
  | .A4 => tabA4
  | .B => tabB
  | .Bbar => tabBbar
  | .C1 => tabC1
  | .C2 => tabC2
  | .C3 => tabC3
  | .D1 => tabD1
  | .D2 => tabD2
  | .E => tabE
  | .E2 => tabE2
  | .E4 => tabE4
  | .E5 => tabE5
  | .Ebar => tabEbar
  | .F => tabF
  | .G => tabG

theorem GliderKind.tab_eq (g : GliderKind) :
    g.tab = phaseTable g.word.core g.word.k g.word.pl g.word.pr g.returns.T := by
  cases g <;> first
    | exact tabA_eq
    | exact tabA2_eq
    | exact tabA3_eq
    | exact tabA4_eq
    | exact tabB_eq
    | exact tabBbar_eq
    | exact tabC1_eq
    | exact tabC2_eq
    | exact tabC3_eq
    | exact tabD1_eq
    | exact tabD2_eq
    | exact tabE_eq
    | exact tabE2_eq
    | exact tabE4_eq
    | exact tabE5_eq
    | exact tabEbar_eq
    | exact tabF_eq
    | exact tabG_eq

def GliderKind.gdef (g : GliderKind) : GDef := ⟨g.word.core, g.word.k, g.word.pl, g.word.pr, g.returns.T, g.tab⟩

set_option maxRecDepth 100000 in
theorem GliderKind.gdef_ok : ∀ g : GliderKind, g.gdef.allOk = true := by
  intro g; cases g <;> decide +kernel

theorem GliderKind.phase (g : GliderKind) (t : Nat) (ht : t < g.returns.T) :
    evolve t (gliderRow g.word.core g.word.k g.word.pl g.word.pr) = g.gdef.rowAt t :=
  GDef.phase _ g.gdef_ok t ht

theorem foldl_len (f : Nat → Int × Nat × Nat → Int × Nat × Nat) (T : Nat) :
    ∀ (l : List (Int × Nat × Nat)) (e : Int × Nat × Nat),
    ((List.range T).foldl (fun (acc : List (Int × Nat × Nat) × (Int × Nat × Nat)) t =>
      (acc.1 ++ [acc.2], f t acc.2)) (l, e)).1.length = l.length + T := by
  induction T with
  | zero => intro l e; simp
  | succ T ih => intro l e; rw [List.range_succ, List.foldl_append]; simp [ih]; omega
theorem phaseTable_length (core k : Nat) (pl pr : Int) (T : Nat) : (phaseTable core k pl pr T).length = T := by
  unfold phaseTable; rw [foldl_len]; simp
theorem GliderKind.gdef_tab_length (g : GliderKind) : g.gdef.tab.length = g.returns.T := by
  show g.tab.length = _; rw [g.tab_eq]; exact phaseTable_length _ _ _ _ _

end Rule110
