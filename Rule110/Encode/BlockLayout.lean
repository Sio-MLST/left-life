import Rule110.Encode.Blocks
import Rule110.Ether.BlockGliders

namespace Rule110

def Part.key (q : Part) : GliderKind × Nat × Int := (q.kind, q.t, q.off)

theorem Part.eq_of_key {a b : Part} (h : a.key = b.key) : a = b := by
  obtain ⟨k, t, ht, off⟩ := a
  obtain ⟨k', t', ht', off'⟩ := b
  simp only [Part.key, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

abbrev blockA4 (τ x : Int) : Part := clusterTime .A4 τ x (by decide)
abbrev blockE (τ x : Int) : Part := clusterTime .E τ x (by decide)
abbrev blockE2 (τ x : Int) : Part := clusterTime .E2 τ x (by decide)
abbrev blockE4 (τ x : Int) : Part := clusterTime .E4 τ x (by decide)
abbrev blockE5 (τ x : Int) : Part := clusterTime .E5 τ x (by decide)
abbrev blockEbar (τ x : Int) : Part := clusterTime .Ebar τ x (by decide)

def blockGliders : Block → List Part
  | .A => []
  | .B => [blockA4 1 17]
  | .C => [blockEbar 5 129]
  | .D => [blockEbar 10 17, blockEbar 23 48]
  | .E => [blockEbar 10 17, blockEbar 17 136, blockEbar 24 255, blockEbar 1 366]
  | .F => [blockEbar 10 17, blockEbar 17 136, blockEbar 18 231, blockEbar 25 350]
  | .G => [blockEbar 10 17, blockEbar 7 68, blockE 8 96, blockE4 1 156, blockEbar 5 199, blockEbar 9 236, blockEbar 13 287,
      blockEbar 10 310, blockEbar 6 357]
  | .H => [blockEbar 10 17, blockEbar 18 42, blockEbar 24 73, blockEbar 25 112, blockEbar 3 129, blockEbar 6 176, blockEbar 2 223]
  | .I => [blockEbar 10 17, blockEbar 18 42, blockEbar 0 89, blockEbar 11 112, blockEbar 19 137, blockEbar 22 184, blockEbar 18 231]
  | .J => [blockEbar 10 17, blockEbar 24 66, blockEbar 6 113, blockEbar 17 136, blockEbar 25 161, blockEbar 28 208, blockEbar 24 255]
  | .K => [blockEbar 10 17, blockE5 2 45, blockE2 5 86, blockE4 5 154, blockEbar 9 197, blockEbar 13 234, blockEbar 17 285,
      blockEbar 14 308, blockEbar 10 355]
  | .L => [blockEbar 10 17, blockE5 2 45, blockE2 5 86, blockE4 11 178, blockEbar 18 205, blockEbar 25 226, blockEbar 9 253]

def blockR : Block → Nat
  | .A => 0 | .B => 0 | .C => 112 | .D => 23 | .E => 349 | .F => 325
  | .G => 340 | .H => 206 | .I => 206 | .J => 230 | .K => 338 | .L => 236

def blockr : Block → Nat
  | .A => 0 | .B => 0 | .C => 7 | .D => 19 | .E => 11 | .F => 17
  | .G => 6 | .H => 10 | .I => 24 | .J => 18 | .K => 2 | .L => 3

def blockLeft (b : Block) (p : Nat) : Int :=
  match b with
  | .A | .C => 2 - (p : Int) % 3 + 2 * ((p : Int) / 3)
  | .B => (if p % 3 = 0 then 1 else if p % 3 = 1 then 0 else 4) + 2 * ((p : Int) / 3)
  | _ => ((p : Int) - 2) % 30 - 8 * (((p : Int) - 2) / 30)

def blockRight (b : Block) (p : Nat) : Int :=
  match b with
  | .A => 30 - (p : Int) % 3 + 2 * ((p : Int) / 3)
  | .B => 36 - (p : Int) % 3 + 2 * ((p : Int) / 3)
  | _ => blockR b + ((p : Int) - blockr b) % 30 - 8 * (((p : Int) - blockr b) / 30)

def blockChainBlocks : List Block := [.D, .E, .F, .G, .H, .I, .J, .K, .L]

def blockDelta (X Y : Block) : Option Nat :=
  if Y ∈ blockChainBlocks then
    match X with
    | .A => none | .B => none | .C => some 25 | .D => some 13 | .E => some 21 | .F => some 15
    | .G => some 26 | .H => some 22 | .I => some 8 | .J => some 14 | .K => some 0 | .L => some 29
  else
    match X, Y with
    | .A, .A => some 0
    | .A, .B => some 2
    | .B, .A => some 0
    | .B, .C => some 0
    | _, _ => none

def blockSeam : Part := blockEbar 10 17

def blockOffset (b : Block) : Nat :=
  match blockDelta b .D with
  | some δ => δ
  | none => 0

def blockShift (b : Block) : Int := blockRight b 0 - blockLeft .D (blockOffset b)

def blockMove (b : Block) (q : Part) : Part := (q.advanceN (blockOffset b)).shift (blockShift b)

def blockLeftPhase (b : Block) (p : Nat) : Int :=
  match (blockGliders b).head? with
  | some g => (g.advanceN p).left
  | none => 1 + 4 * (p : Int)

def blockRightPhase (b : Block) (p : Nat) : Int :=
  match (blockGliders b).getLast? with
  | some g => (g.advanceN p).right
  | none => 1 + 4 * (p : Int)

def blockFitB (gs : List Part) : Bool :=
  (gs.zip gs.tail).all fun g => (g.1.right - g.2.left) % 14 == 0 && apartOneCycle g.1 g.2

def blockJoinB (X Y : Block) : Bool :=
  match blockDelta X Y with
  | none => false
  | some δ =>
    let w := blockRight X 0 - blockLeft Y δ
    (List.range 30).all (fun p => blockRight X p - blockLeft Y (p + δ) == w) &&
      (blockRightPhase X 0 - (blockLeftPhase Y δ - w)) % 14 == 0

theorem block_fit_D : blockFitB (blockGliders .D) = true := by decide +kernel
theorem block_fit_E : blockFitB (blockGliders .E) = true := by decide +kernel
theorem block_fit_F : blockFitB (blockGliders .F) = true := by decide +kernel
theorem block_fit_G : blockFitB (blockGliders .G) = true := by decide +kernel
theorem block_fit_H : blockFitB (blockGliders .H) = true := by decide +kernel
theorem block_fit_I : blockFitB (blockGliders .I) = true := by decide +kernel
theorem block_fit_J : blockFitB (blockGliders .J) = true := by decide +kernel
theorem block_fit_K : blockFitB (blockGliders .K) = true := by decide +kernel
theorem block_fit_L : blockFitB (blockGliders .L) = true := by decide +kernel

theorem block_left_seam : ∀ b ∈ blockChainBlocks,
    (blockGliders b).head?.map Part.key = some blockSeam.key := by decide +kernel

def blockRightSeamB (b : Block) : Bool :=
  (blockGliders b).getLast?.map Part.key == some (blockEbar (12 - (blockr b : Int)) (17 + (blockR b : Int))).key

theorem block_right_seam_C : blockRightSeamB .C = true := by decide +kernel
theorem block_right_seam_D : blockRightSeamB .D = true := by decide +kernel
theorem block_right_seam_E : blockRightSeamB .E = true := by decide +kernel
theorem block_right_seam_F : blockRightSeamB .F = true := by decide +kernel
theorem block_right_seam_G : blockRightSeamB .G = true := by decide +kernel
theorem block_right_seam_H : blockRightSeamB .H = true := by decide +kernel
theorem block_right_seam_I : blockRightSeamB .I = true := by decide +kernel
theorem block_right_seam_J : blockRightSeamB .J = true := by decide +kernel
theorem block_right_seam_K : blockRightSeamB .K = true := by decide +kernel
theorem block_right_seam_L : blockRightSeamB .L = true := by decide +kernel

theorem block_delta_seam : ∀ X ∈ Block.C :: blockChainBlocks, ∀ Y ∈ blockChainBlocks,
    blockDelta X Y = some ((2 - (blockr X : Int)) % 30).toNat := by decide +kernel

theorem block_join_A : [Block.A, .B].all (blockJoinB .A) = true := by decide +kernel
theorem block_join_B : [Block.A, .C].all (blockJoinB .B) = true := by decide +kernel
theorem block_join_C : (blockGliders .C).getLast?.map Part.key = some (blockMove .C blockSeam).key := by
  decide +kernel
theorem block_join_D : (blockGliders .D).getLast?.map Part.key = some (blockMove .D blockSeam).key := by
  decide +kernel
theorem block_join_E : (blockGliders .E).getLast?.map Part.key = some (blockMove .E blockSeam).key := by
  decide +kernel
theorem block_join_F : (blockGliders .F).getLast?.map Part.key = some (blockMove .F blockSeam).key := by
  decide +kernel
theorem block_join_G : (blockGliders .G).getLast?.map Part.key = some (blockMove .G blockSeam).key := by
  decide +kernel
theorem block_join_H : (blockGliders .H).getLast?.map Part.key = some (blockMove .H blockSeam).key := by
  decide +kernel
theorem block_join_I : (blockGliders .I).getLast?.map Part.key = some (blockMove .I blockSeam).key := by
  decide +kernel
theorem block_join_J : (blockGliders .J).getLast?.map Part.key = some (blockMove .J blockSeam).key := by
  decide +kernel
theorem block_join_K : (blockGliders .K).getLast?.map Part.key = some (blockMove .K blockSeam).key := by
  decide +kernel
theorem block_join_L : (blockGliders .L).getLast?.map Part.key = some (blockMove .L blockSeam).key := by
  decide +kernel

theorem block_B_before_C :
    (blockGliders .B).all (fun a => (blockGliders .C).all fun c =>
      (a.advanceN 48).before ((c.advanceN 48).shift (blockRight .B 48 - blockLeft .C 48))) = true := by
  decide +kernel

def blockClearB (b : Block) (gs : List Part) : Bool :=
  (List.range 30).all fun p =>
    gs.dropLast.all (fun g => decide ((g.advanceN p).hi ≤ blockRight b p)) &&
      gs.tail.all (fun g => decide (blockLeft b p ≤ (g.advanceN p).lo))

theorem block_clear_D : blockClearB .D (blockGliders .D) = true := by decide +kernel
theorem block_clear_E : blockClearB .E (blockGliders .E) = true := by decide +kernel
theorem block_clear_F : blockClearB .F (blockGliders .F) = true := by decide +kernel
theorem block_clear_G : blockClearB .G (blockGliders .G) = true := by decide +kernel
theorem block_clear_H : blockClearB .H (blockGliders .H) = true := by decide +kernel
theorem block_clear_I : blockClearB .I (blockGliders .I) = true := by decide +kernel
theorem block_clear_J : blockClearB .J (blockGliders .J) = true := by decide +kernel
theorem block_clear_K : blockClearB .K (blockGliders .K) = true := by decide +kernel
theorem block_clear_L : blockClearB .L (blockGliders .L) = true := by decide +kernel

def blockClassB (gs : List Part) (u o : Int) : Bool :=
  (gs.zip gs.tail).all fun g =>
    match g.1.asEbar, g.2.asEbar with
    | some a, some c => (ebarSpacing a c).1 % (upMod : Int) == u && (ebarSpacing a c).2 % (overMod : Int) == o
    | _, _ => false

theorem block_class_E : blockClassB (blockGliders .E) 4 3 = true := by decide +kernel
theorem block_class_F : blockClassB (blockGliders .F) 4 3 = true := by decide +kernel

end Rule110
