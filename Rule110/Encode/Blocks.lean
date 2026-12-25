import Rule110.Machine.CyclicTag
import Rule110.Rule.Rows
import Rule110.Machine.Lengths

namespace Rule110

inductive Block | A | B | C | D | E | F | G | H | I | J | K | L
  deriving DecidableEq, Repr

structure BlockData where
  row : Nat → List Bool
  phaseRight : Nat → Nat
  phaseLeft : Nat → Nat
  period : Nat
  period_pos : 0 < period
  row_periodic : ∀ p, row (p + period) = row p

structure BlockTable where
  data : Block → BlockData
  rowC : List Bool
  phaseRightOfC : Nat
  phaseLeftOfC : Nat

def BlockTable.walkRight (T : BlockTable) : List Block → Nat → List (List Bool) × Nat
  | [], p => ([], p)
  | b :: bs, p =>
      let d := T.data b
      let (rs, p') := T.walkRight bs (d.phaseRight p)
      (d.row p :: rs, p')

def BlockTable.walkLeft (T : BlockTable) : List Block → Nat → List (List Bool) × Nat
  | [], p => ([], p)
  | b :: bs, p =>
      let d := T.data b
      let (rs, p') := T.walkLeft bs (d.phaseLeft p)
      (d.row p :: rs, p')

def BlockTable.periodicAux (T : BlockTable) (walk : BlockTable → List Block → Nat → List (List Bool) × Nat)
    (seq : List Block) (P p0 : Nat) : Nat → Nat → Option (List (List Bool))
  | 0, _ => none
  | fuel + 1, p =>
      let (rs, p') := walk T seq p
      if p' % P = p0 % P then some rs else (T.periodicAux walk seq P p0 fuel p').map (rs ++ ·)

def BlockTable.periodic (T : BlockTable) (walk : BlockTable → List Block → Nat → List (List Bool) × Nat)
    (seq : List Block) (p0 : Nat) : Option (List (List Bool)) :=
  match seq.head? with
  | some b => T.periodicAux walk seq (T.data b).period p0 (T.data b).period p0
  | none => none

def movingDataBlocks : List Sym → List Block
  | [] => []
  | .N :: t => .E :: .D :: movingDataBlocks t
  | .Y :: t => .F :: .D :: movingDataBlocks t

def centralBlocks (tape : List Sym) : List Block :=
  let body := movingDataBlocks tape
  .C :: (body.dropLast ++ (if body.isEmpty then [] else [.G]))

def appendantBlocks : List Sym → List Block
  | [] => [.L]
  | a =>
      match a.flatMap (fun | .Y => [Block.I, .I] | .N => [Block.I, .J]) with
      | Block.I :: rest => Block.K :: Block.H :: rest
      | other => other

def rightBlocks (appendants : List (List Sym)) : Option (List Block) :=
  match appendants.flatMap appendantBlocks with
  | Block.K :: rest => some (rest ++ [Block.K])
  | _ => none

def leftV (appendants : List (List Sym)) : Nat :=
  76 * ((appendants.flatMap id).filter (· == Sym.Y)).length
  + 80 * ((appendants.flatMap id).filter (· == Sym.N)).length
  + 60 * (appendants.filter (fun a => !a.isEmpty)).length
  + 43 * (appendants.filter (fun a => a.isEmpty)).length

def leftBlocks (v : Nat) : List Block :=
  List.replicate v .A ++ [.B] ++ List.replicate 13 .A ++ [.B] ++ List.replicate 11 .A ++ [.B]
    ++ List.replicate 12 .A ++ [.B]

def BlockTable.compile (T : BlockTable) (appendants : List (List Sym)) (tape : List Sym) : Option InitialRow :=
  match rightBlocks appendants with
  | none => none
  | some right =>
      let (centreRows, pCentre) := T.walkRight (centralBlocks tape).tail T.phaseRightOfC
      let leftSeq := (leftBlocks (leftV appendants)).reverse
      match T.periodic BlockTable.walkRight right pCentre,
            T.periodic BlockTable.walkLeft leftSeq T.phaseLeftOfC with
      | some rightRows, some leftRows =>
          if hl : leftRows.reverse.flatMap (fun r => r) = [] then none else
          if hr : rightRows.flatten = [] then none else
          some { left := leftRows.reverse.flatMap (fun r => r)
                 centre := T.rowC ++ centreRows.flatten
                 right := rightRows.flatten
                 left_ne := hl
                 right_ne := hr }
      | _, _ => none

def compile (T : BlockTable) (M : TM) (cfg : TMConfig M) : Option InitialRow :=
  T.compile (cyclicOfTM M cfg).appendants (cyclicTapeOfTM M cfg)

def BlockTable.FiniteState (T : BlockTable) (N : Nat) : Prop :=
  0 < N ∧ ∀ b : Block, (T.data b).period ∣ N ∧
    (∀ p, (T.data b).phaseRight p % N = (T.data b).phaseRight (p % N) % N) ∧
    (∀ p, (T.data b).phaseLeft p % N = (T.data b).phaseLeft (p % N) % N)

end Rule110
