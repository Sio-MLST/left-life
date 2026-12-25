import Rule110.Ether.Tiling

namespace Rule110

abbrev Piece := Int × Nat × Nat × Int

def lastPhase : Int → List Piece → Int
  | pl, [] => pl
  | _, (_, _, _, p) :: rest => lastPhase p rest

theorem placeRow_left (pl : Int) (ps : List Piece) (L i : Int) (h : ps.all (fun p => decide (L ≤ p.1)) = true)
    (hi : i < L) : placeRow pl ps i = etherRow (i + pl) := by
  cases ps with
  | nil => rfl
  | cons p rest =>
    obtain ⟨s, c, k, q⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [placeRow]
    rw [ite_eq_left (by omega)]

theorem placeRow_right (pl : Int) (ps : List Piece) (R i : Int)
    (h : ps.all (fun p => decide (p.1 + p.2.2.1 ≤ R)) = true) (hi : R ≤ i) :
    placeRow pl ps i = etherRow (i + lastPhase pl ps) := by
  induction ps generalizing pl with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨s, c, k, q⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [placeRow, lastPhase]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ih q h.2

theorem evolve_placeRow (P : Int) (inp out : List Piece) (L R : Int) (T m : Nat)
    (hinL : inp.all (fun p => decide (L ≤ p.1)) = true) (hinR : inp.all (fun p => decide (p.1 + p.2.2.1 ≤ R)) = true)
    (houtL : out.all (fun p => decide (L ≤ p.1)) = true) (houtR : out.all (fun p => decide (p.1 + p.2.2.1 ≤ R)) = true)
    (hph : (lastPhase (P + 4 * T) out - (lastPhase P inp + 4 * T)) % 14 = 0) (hm : 2 * T ≤ m) (hLR : L ≤ R)
    (hc : bitsAgree (bitRun ((R - L).toNat + 2 * m) T (bitsOf (placeRow P inp) (L - m) ((R - L).toNat + 2 * m)))
            (bitsOf (placeRow (P + 4 * T) out) (L - m) ((R - L).toNat + 2 * m)) (0 + T)
            ((R - L).toNat + 2 * m - T) = true) :
    evolve T (placeRow P inp) = placeRow (P + 4 * T) out := by
  have h14 : (14 : Int) ∣ lastPhase (P + 4 * T) out - (lastPhase P inp + 4 * T) := Int.dvd_of_emod_eq_zero hph
  refine evolve_eq_of_check _ _ L R P (lastPhase P inp) T m (fun i hi => placeRow_left P inp L i hinL hi)
    (fun i hi => placeRow_right P inp R i hinR hi) (fun i hi => ?_) (fun i hi => ?_) hm hLR hc
  · rw [placeRow_left _ _ L i houtL hi]; congr 1; omega
  · rw [placeRow_right _ _ R i houtR hi,
      show i + lastPhase (P + 4 * T) out
        = (i + lastPhase P inp + 4 * T) + (lastPhase (P + 4 * T) out - (lastPhase P inp + 4 * T)) by omega]
    exact etherRow_period _ _ h14

def lowestBit (x : Nat) : Nat := Nat.log2 (x ^^^ (x &&& (x - 1)))

def resumeAt (w n : Nat) (a : Int) (e : Nat) : Option Int :=
  if e + 28 ≤ n then
    ((List.range 14).map fun q : Nat => (q : Int)).find? fun q => (w >>> e) % 2 ^ 28 == etherFast (a + e + q) 28
  else none

def readFrom (w n : Nat) (a : Int) : Nat → Nat → Int → Option (List Piece)
  | 0, _, _ => none
  | f + 1, j, P =>
    let diff := ((w ^^^ etherFast (a + P) n) % 2 ^ n) >>> j
    if diff = 0 then some [] else
    let s := j + lowestBit diff
    match (List.range (n - s)).findSome? (fun i => (resumeAt w n a (s + i + 1)).map fun q => (s + i + 1, q)) with
    | some (e, q) => if s < e then (readFrom w n a f e q).map ((a + s, (w >>> s) % 2 ^ (e - s), e - s, q) :: ·)
                     else none
    | none => none

def allKinds : List GliderKind :=
  [.A, .A2, .A3, .A4, .B, .Bbar, .C1, .C2, .C3, .D1, .D2, .E, .E2, .E4, .E5, .Ebar, .F, .G]

def placeOne (P : Int) (p : Piece) : Option PlacedGlider :=
  allKinds.findSome? fun g => (List.range g.returns.T).attach.findSome? fun ⟨t, ht⟩ =>
    match g.gdef.tab[t]? with
    | none => none
    | some e =>
      let d := p.1 - e.1
      if p.2.1 == e.2.1 && p.2.2.1 == e.2.2 && (P - (g.gdef.pl + 4 * (t : Int) - d)) % 14 == 0 &&
        (p.2.2.2 - (g.gdef.pr + 4 * (t : Int) - d)) % 14 == 0 then some ⟨g, t, List.mem_range.mp ht, d⟩ else none

def placeAll : Int → List Piece → Option (List PlacedGlider)
  | _, [] => some []
  | P, p :: rest => (placeOne P p).bind fun g => (placeAll p.2.2.2 rest).map (g :: ·)

def apart : List (Int × Int) → Bool
  | a :: b :: rest => decide (a.2 * b.1 ≤ b.2 * a.1) && apart (b :: rest)
  | _ => true

def inOrder : List PlacedGlider → Bool
  | p :: q :: rest => decide (p.hi + 2 ≤ q.lo) && inOrder (q :: rest)
  | _ => true

def advanceN : Nat → PlacedGlider → PlacedGlider
  | 0, g => g
  | n + 1, g => advanceN n g.advance

def clearFor (n : Nat) (gs : List PlacedGlider) : Bool :=
  (List.range n).all fun r => inOrder (gs.map fun g => advanceN r g)

def jointPeriod (gs : List PlacedGlider) : Nat := (gs.map fun g => g.kind.returns.T).foldl Nat.lcm 1

def divergent (P : Int) (ps : List Piece) : Bool :=
  match placeAll P ps with
  | some gs => clearFor (jointPeriod gs + 1) gs && apart (gs.map fun g => ((g.kind.returns.T : Int), g.kind.returns.d))
  | none => false

def horizon : Nat := 2000

def frameLo (inp : List Piece) : Option Int :=
  match inp with
  | [] => none
  | p :: rest => some ((rest.map (·.1)).foldl min p.1 - 30 - horizon)

def frameN (inp : List Piece) : Option Nat :=
  match inp with
  | [] => none
  | p :: rest => (frameLo inp).map fun lo =>
      (((rest.map fun q => q.1 + (q.2.2.1 : Int)).foldl max (p.1 + (p.2.2.1 : Int))) - lo).toNat + 30 + horizon

def runFrom (P a : Int) (N : Nat) : Nat → Nat → Nat → Option (Nat × List Piece)
  | 0, _, _ => none
  | f + 1, t, w =>
    let n := N - 2 * t
    match readFrom ((w >>> t) % 2 ^ n) n (a + t) n 0 (P + 4 * t) with
    | none => none
    | some ps => if 0 < t && divergent (P + 4 * t) ps then some (t, ps) else runFrom P a N f (t + 1) (bitStep N w)

def runOf (P : Int) (inp : List Piece) : Option (Nat × List Piece) := do
  let lo ← frameLo inp
  let N ← frameN inp
  runFrom P lo N horizon 0 (bitsOf (placeRow P inp) lo N)

def timeOf (P : Int) (inp : List Piece) : Option Nat :=
  (runOf P inp).map Prod.fst

def outRow (P : Int) (inp : List Piece) : Option Row :=
  (runOf P inp).map fun r => placeRow (P + 4 * r.1) r.2

def collideOk (P : Int) (inp : List Piece) : Bool :=
  match runOf P inp, frameLo inp, frameN inp with
  | some (t, ps), some lo, some N =>
    let L := lo + t
    let R := lo + N - t
    inp.all (fun p => decide (L ≤ p.1)) && inp.all (fun p => decide (p.1 + p.2.2.1 ≤ R)) &&
      ps.all (fun p => decide (L ≤ p.1)) && ps.all (fun p => decide (p.1 + p.2.2.1 ≤ R)) &&
      decide ((lastPhase (P + 4 * t) ps - (lastPhase P inp + 4 * t)) % 14 = 0) && decide (L ≤ R) &&
      bitsAgree (bitRun ((R - L).toNat + 2 * (2 * t)) t (bitsOf (placeRow P inp) (L - 2 * t) ((R - L).toNat + 2 * (2 * t))))
        (bitsOf (placeRow (P + 4 * t) ps) (L - 2 * t) ((R - L).toNat + 2 * (2 * t))) (0 + t)
        ((R - L).toNat + 2 * (2 * t) - t)
  | _, _, _ => false

theorem collide_sound (P : Int) (inp : List Piece) (h : collideOk P inp = true) :
    ∃ t ps, runOf P inp = some (t, ps) ∧ evolve t (placeRow P inp) = placeRow (P + 4 * t) ps := by
  unfold collideOk at h
  rcases hr : runOf P inp with _ | ⟨t, ps⟩ <;> rcases hl : frameLo inp with _ | lo <;>
    rcases hn : frameN inp with _ | N <;> simp only [hr, hl, hn] at h <;> try exact absurd h (by decide)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact ⟨t, ps, rfl, evolve_placeRow P inp ps _ _ t (2 * t) h1 h2 h3 h4 h5 (Nat.le_refl _) h6 h7⟩

end Rule110
