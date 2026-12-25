namespace Rule110

abbrev Row := Int → Bool

def table : Bool → Bool → Bool → Bool
  | true,  true,  true  => false
  | true,  true,  false => true
  | true,  false, true  => true
  | true,  false, false => false
  | false, true,  true  => true
  | false, true,  false => true
  | false, false, true  => true
  | false, false, false => false

def step (x : Row) : Row := fun i => table (x (i - 1)) (x i) (x (i + 1))

def evolve : Nat → Row → Row
  | 0, x => x
  | t + 1, x => step (evolve t x)

structure InitialRow where
  left   : List Bool
  centre : List Bool
  right  : List Bool
  left_ne : left ≠ []
  right_ne : right ≠ []

def InitialRow.toRow (s : InitialRow) : Row :=
  fun i =>
    if i < 0 then
      have hl : 0 < s.left.length := List.length_pos_iff.mpr s.left_ne
      s.left[s.left.length - 1 - (((-1 - i).toNat) % s.left.length)]'(by omega)
    else if h : i.toNat < s.centre.length then
      s.centre[i.toNat]
    else
      have hr : 0 < s.right.length := List.length_pos_iff.mpr s.right_ne
      s.right[(i.toNat - s.centre.length) % s.right.length]'(Nat.mod_lt _ hr)

def spatial (x : Row) (j : Int) (n : Nat) : List Bool :=
  (List.range n).map (fun (k : Nat) => x (j + Int.ofNat k))

def Shows (pattern : List Bool) (r : InitialRow) : Prop :=
  ∃ t j, spatial (evolve t r.toRow) j pattern.length = pattern

inductive Direction | left | right

structure TuringMachine where
  lastState : Nat
  lastSymbol : Nat
  rule : Fin (lastState + 1) → Fin (lastSymbol + 1) →
    Option (Fin (lastSymbol + 1) × Direction × Fin (lastState + 1))

namespace TuringMachine

variable (M : TuringMachine)

abbrev State := Fin (M.lastState + 1)
abbrev Symbol := Fin (M.lastSymbol + 1)

structure Configuration where
  state : M.State
  head : Int
  tape : Int → M.Symbol

def start (input : List M.Symbol) : M.Configuration where
  state := 0
  head := 0
  tape i := if i < 0 then 0 else input.getD i.toNat 0

def next (c : M.Configuration) : Option M.Configuration :=
  match M.rule c.state (c.tape c.head) with
  | none => none
  | some (written, direction, state) => some {
      state := state
      head := match direction with | .left => c.head - 1 | .right => c.head + 1
      tape := fun i => if i = c.head then written else c.tape i }

def run : Nat → M.Configuration → Option M.Configuration
  | 0, c => some c
  | n + 1, c => (run n c).bind M.next

def Halts (input : List M.Symbol) : Prop := ∃ n, M.run n (M.start input) = none

end TuringMachine

inductive Data
  | nil
  | cons (head tail : Data)

namespace Data

def head : Data → Data
  | nil => nil
  | cons a _ => a

def tail : Data → Data
  | nil => nil
  | cons _ b => b

def recurse (base step : Data → Data) (parameter : Data) : Data → Data
  | nil => base parameter
  | cons a b => step (cons parameter (cons a (cons b (recurse base step parameter b))))

def ofList : List Data → Data
  | [] => nil
  | a :: as => cons a (ofList as)

def ofNat : Nat → Data
  | 0 => nil
  | n + 1 => cons nil (ofNat n)

def ofBool : Bool → Data
  | false => nil
  | true => cons nil nil

def ofWord {n : Nat} (word : List (Fin n)) : Data := ofList (word.map fun a => ofNat a.val)

def ofBits (bits : List Bool) : Data := ofList (bits.map ofBool)

def ofRow (r : InitialRow) : Data := ofList [ofBits r.left, ofBits r.centre, ofBits r.right]

end Data

inductive PrimitiveRecursive : (Data → Data) → Prop
  | id : PrimitiveRecursive fun x => x
  | nil : PrimitiveRecursive fun _ => .nil
  | cons {f g} : PrimitiveRecursive f → PrimitiveRecursive g → PrimitiveRecursive fun x => .cons (f x) (g x)
  | head : PrimitiveRecursive Data.head
  | tail : PrimitiveRecursive Data.tail
  | comp {f g} : PrimitiveRecursive f → PrimitiveRecursive g → PrimitiveRecursive fun x => f (g x)
  | recurse {f g} : PrimitiveRecursive f → PrimitiveRecursive g →
      PrimitiveRecursive fun x => Data.recurse f g x.head x.tail

def Rule110WeaklyUniversal : Prop :=
  ∃ pattern : List Bool, ∀ M : TuringMachine, ∃ encode : Data → Data, PrimitiveRecursive encode ∧
    ∀ input : List M.Symbol, ∃ r : InitialRow,
      encode (Data.ofWord input) = Data.ofRow r ∧ (M.Halts input ↔ Shows pattern r)

end Rule110
