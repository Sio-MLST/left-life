import Rule110.Fast.CollisionCheck

namespace Rule110

namespace Check

def slipAt (w n : Nat) (a : Int) (j s : Nat) (P : Int) : Option (Nat × Int) :=
  [GliderKind.A, .A2].findSome? fun g => (List.range 14).findSome? fun back =>
    (List.range g.returns.T).findSome? fun t =>
      match g.gdef.tab[t]? with
      | none => none
      | some e =>
        let s' := s - back
        let d : Int := a + s' - e.1
        if decide (back ≤ s) && decide (j ≤ s') && decide (s' + 8 ≤ n) &&
            (P - (g.gdef.pl + 4 * (t : Int) - d)) % 14 == 0 then
          let q := (g.gdef.pr + 4 * (t : Int) - d) % 14
          if (w >>> s') % 2 ^ 8 == etherFast (a + s' + q) 8 then some (s', q) else none
        else none

def readSlips (w n : Nat) (a : Int) : Nat → Nat → Int → Option (List Piece)
  | 0, _, _ => none
  | f + 1, j, P =>
    let diff := ((w ^^^ etherFast (a + P) n) % 2 ^ n) >>> j
    if diff = 0 then some [] else
    let s := j + lowestBit diff
    match slipAt w n a j s P with
    | some (s', q) => (readSlips w n a f s' q).map ((a + s', 0, 0, q) :: ·)
    | none =>
      match (List.range (n - s)).findSome? (fun i => (resumeAt w n a (s + i + 1)).map fun q => (s + i + 1, q)) with
      | some (e, q) => if s < e then (readSlips w n a f e q).map ((a + s, (w >>> s) % 2 ^ (e - s), e - s, q) :: ·)
                       else none
      | none => none

def searchSlipsFrom (inp : List PlacedGlider) (f : Frame) (stop : List PlacedGlider → Bool) :
    Nat → Nat → Nat → List (Int × Int) → Data
  | 0, _, _, _ => ⟨0, [], []⟩
  | k + 1, t, w, es =>
    let es := rawEdges inp f t w :: es
    let n := f.N - 2 * t
    let got : Option (List PlacedGlider) :=
      if t = 0 then none else
        (readSlips ((w >>> t) % 2 ^ n) n (f.a + t) n 0 (f.P + 4 * t)).bind (placeAll (f.P + 4 * t))
    match got with
    | some gs => if stop gs then ⟨t, envelope es.reverse, gs.map code⟩
        else searchSlipsFrom inp f stop k (t + 1) (bitStep f.N w) es
    | none => searchSlipsFrom inp f stop k (t + 1) (bitStep f.N w) es

def searchSlips (inp : List PlacedGlider) (H : Nat) (stop : List PlacedGlider → Bool) : Data :=
  let f := frame inp H
  searchSlipsFrom inp f stop H 0 (start inp f) []

end Check

end Rule110
