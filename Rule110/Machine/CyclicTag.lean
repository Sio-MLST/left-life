import Rule110.Machine.TagSystem

namespace Rule110

inductive Sym | Y | N
  deriving DecidableEq

structure CyclicTagSystem where
  appendants : List (List Sym)

def encodeSymbol (size i : Nat) : List Sym :=
  List.replicate (i - 1) .N ++ [.Y] ++ List.replicate (size - i) .N

def paddedSize (n : Nat) : Nat := 6 * ((n + 5) / 6)

def cyclicOfTag {m s : Nat} (T : TagSystem (Phi m s)) (ord : List (Phi m s)) : CyclicTagSystem :=
  let n := paddedSize ord.length
  let enc := fun φ => encodeSymbol n (ord.idxOf φ + 1)
  { appendants :=
      ord.map (fun φ => (T.rule φ).flatMap enc)
        ++ List.replicate (n - ord.length) []
        ++ List.replicate ((s - 1) * n) [] }

def encodeTape {m s : Nat} (ord : List (Phi m s)) (tape : List (Phi m s)) : List Sym :=
  tape.flatMap (fun φ => encodeSymbol (paddedSize ord.length) (ord.idxOf φ + 1))

def tagOrder (m s : Nat) : List (Phi m s) :=
  (List.finRange m).map .H ++ (List.finRange m).map .L ++ (List.finRange m).map .R ++ (List.finRange m).map .Rstar
    ++ (List.finRange m).flatMap (fun i => (List.finRange s).map (.Hσ i))
    ++ (List.finRange m).flatMap (fun i => (List.finRange s).map (.Lσ i))
    ++ (List.finRange m).flatMap (fun i => (List.finRange s).map (.Rσ i))

def cyclicOfTM (M : TM) (cfg : TMConfig M) : CyclicTagSystem :=
  cyclicOfTag (tagOfTM M cfg) (tagOrder M.m (M.t + 2))

def cyclicTapeOfTM (M : TM) (cfg : TMConfig M) : List Sym :=
  encodeTape (tagOrder M.m (M.t + 2)) (tagTape M cfg)

def CyclicTagSystem.step (C : CyclicTagSystem) (i : Nat) : List Sym → Option (Nat × List Sym)
  | [] => none
  | .Y :: r => some ((i + 1) % C.appendants.length, r ++ C.appendants.getD i [])
  | .N :: r => some ((i + 1) % C.appendants.length, r)

def padAppendant (a : List Sym) : List Sym := a.flatMap (fun σ => σ :: List.replicate 5 .N)

def padToMultipleOfSix (C : CyclicTagSystem) : CyclicTagSystem :=
  { appendants := C.appendants.flatMap (fun a => padAppendant a :: List.replicate 5 []) }

end Rule110
