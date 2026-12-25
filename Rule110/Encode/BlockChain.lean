import Rule110.Encode.BlockLayout

namespace Rule110

def Block.cycleKind : Block → GliderKind
  | .A | .B => .A
  | _ => .Ebar

def Block.cycle (b : Block) : Nat := b.cycleKind.returns.T

theorem Block.cycle_pos (b : Block) : 0 < b.cycle := b.cycleKind.returns.pos

def gliderLine (ph : Int) : List Part → Row
  | [] => etherAt ph
  | g :: gs => placeRow g.left (partPieces (g :: gs))

def lineAt (gs : List Part) (p : Nat) : Row := gliderLine (1 + 4 * (p : Int)) (gs.map (Part.advanceN p))

structure BlockDesign where
  gliders : Block → List Part

def blockDesign : BlockDesign := ⟨blockGliders⟩

namespace BlockDesign

variable (D : BlockDesign)

def blockRow (b : Block) (p : Nat) : List Bool :=
  spatial (lineAt (D.gliders b) p) (blockLeft b p) (blockRight b p - blockLeft b p).toNat

def chain : List Block → List Part
  | [] => [blockSeam]
  | b :: bs => (D.gliders b).dropLast ++ (chain bs).map (blockMove b)

def rightOffset (_D : BlockDesign) (b : Block) : Nat := blockOffset b

def leftOffset (_D : BlockDesign) (b : Block) : Nat :=
  match blockDelta .A b with
  | some δ => (GliderKind.A.returns.T - δ % GliderKind.A.returns.T) % GliderKind.A.returns.T
  | none => 0

def data (b : Block) : BlockData where
  row p := D.blockRow b (p % b.cycle)
  phaseRight p := (p + D.rightOffset b) % b.cycle
  phaseLeft p := (p + D.leftOffset b) % b.cycle
  period := b.cycle
  period_pos := b.cycle_pos
  row_periodic p := by simp [Nat.add_mod_right]

def table : Option BlockTable :=
  some { data := D.data
         rowC := D.blockRow .C 48
         phaseRightOfC := (48 + D.rightOffset .C) % Block.C.cycle
         phaseLeftOfC := 48 % Block.B.cycle }

theorem data_of_table {T : BlockTable} (hT : D.table = some T) (b : Block) : T.data b = D.data b := by
  simp only [table, Option.some.injEq] at hT
  subst hT
  rfl

theorem rowC_of_table {T : BlockTable} (hT : D.table = some T) :
    T.rowC = D.blockRow .C 48 ∧ T.phaseRightOfC = 13 ∧ T.phaseLeftOfC = 0 := by
  simp only [table, Option.some.injEq] at hT
  subst hT
  exact ⟨rfl, by show (48 + blockOffset .C) % Block.C.cycle = 13; decide +kernel, rfl⟩

theorem data_shape {T : BlockTable} (hT : D.table = some T) (b : Block) :
    (T.data b).period = b.cycle ∧
      ∃ r, ∀ p, (T.data b).phaseRight p = (p + r) % b.cycle ∧ (T.data b).phaseLeft p = (p + D.leftOffset b) % b.cycle := by
  rw [D.data_of_table hT]
  exact ⟨rfl, D.rightOffset b, fun _ => ⟨rfl, rfl⟩⟩

def ChainBlock (b : Block) : Prop := b ≠ .A ∧ b ≠ .B ∧ b ≠ .C

structure BlockFits (b : Block) : Prop where
  first : (D.gliders b).head?.map Part.key = some blockSeam.key
  last : (D.gliders b).getLast?.map Part.key = some (blockMove b blockSeam).key
  two : 2 ≤ (D.gliders b).length
  fit : blockFitB (D.gliders b) = true
  kinds : ∀ g ∈ D.gliders b, ClusterKind g.kind
  clear : blockClearB b (D.gliders b) = true

def SeamSpacing : Prop := ∀ b, ChainBlock b → D.BlockFits b

def SeamsJoin : Prop :=
  ∀ T, D.table = some T → ∀ bs : List Block, (∀ b ∈ bs, ChainBlock b) → ∀ p, p < 30 →
    (T.walkRight bs p).1.flatten =
      spatial (lineAt (D.chain bs) p) (blockLeft .D p) (T.walkRight bs p).1.flatten.length

end BlockDesign

end Rule110
