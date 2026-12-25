import Rule110.Encode.Requirements
import Rule110.Clusters.Chain

namespace Rule110

theorem block_bOssifier : (blockDesign.gliders .B).map Part.kind = [.A4] := by decide +kernel

theorem block_cStart : blockDesign.gliders .C = [blockMove .C blockSeam] := by
  show [blockEbar 5 129] = [blockMove .C blockSeam]
  rw [Part.eq_of_key (show (blockEbar 5 129).key = (blockMove .C blockSeam).key by decide +kernel)]

theorem block_movingDataClass : ∀ b, b = .E ∨ b = .F → blockClassB (blockDesign.gliders b) 4 3 = true := by
  intro b hb
  rcases hb with rfl | rfl
  · exact block_class_E
  · exact block_class_F

theorem BlockDesign.table_finite (D : BlockDesign) (T : BlockTable) (hT : D.table = some T) : T.FiniteState 30 := by
  refine ⟨by decide, fun b => ?_⟩
  obtain ⟨hp, r, hr⟩ := D.data_shape hT b
  have hc : b.cycle = 3 ∨ b.cycle = 30 := by cases b <;> decide
  refine ⟨?_, fun p => ?_, fun p => ?_⟩
  · rw [hp]; rcases hc with h | h <;> rw [h] <;> decide
  · rw [(hr p).1, (hr (p % 30)).1]; rcases hc with h | h <;> rw [h] <;> omega
  · rw [(hr p).2, (hr (p % 30)).2]; rcases hc with h | h <;> rw [h] <;> omega

theorem block_finite (T : BlockTable) (hT : blockDesign.table = some T) : ∃ N, T.FiniteState N :=
  ⟨30, blockDesign.table_finite T hT⟩

theorem block_table : ∃ T, blockDesign.table = some T := ⟨_, rfl⟩

theorem block_leftOffset_B : blockDesign.leftOffset .B ≠ 0 := by decide

def leftVB (D : BlockDesign) : Bool :=
  match D.aHeightScaled, D.seamRowsScaled .H, D.seamRowsScaled .I, D.seamRowsScaled .J, D.seamRowsScaled .K,
      D.seamRowsScaled .L with
  | some a, some sH, some sI, some sJ, some sK, some sL =>
    decide (0 < a) && decide (2 * (sI + sI) ≤ a * 76) && decide (2 * (sI + sJ) ≤ a * 80) &&
      decide (2 * (sK + sH - sI) ≤ a * 60) && decide (2 * sL ≤ a * 43)
  | _, _, _, _, _, _ => false

theorem leftVB_sound (D : BlockDesign) (h : leftVB D = true) : D.LeftVRequirement 76 80 60 43 := by
  unfold leftVB at h
  split at h
  · rename_i a sH sI sJ sK sL ha hH hI hJ hK hL
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
    exact ⟨a, sH, sI, sJ, sK, sL, ha, hH, hI, hJ, hK, hL, h0, h1, h2, h3, h4⟩
  · exact absurd h (by simp)

theorem block_leftVB : leftVB blockDesign = true := by decide +kernel

theorem block_leftV : blockDesign.LeftVRequirement 76 80 60 43 := leftVB_sound _ block_leftVB

theorem block_seams : blockDesign.SeamSpacing := by
  intro b hb
  obtain ⟨hA, hB, hC⟩ := hb
  cases b with
  | A => exact absurd rfl hA
  | B => exact absurd rfl hB
  | C => exact absurd rfl hC
  | D => exact ⟨block_left_seam .D (by decide), block_join_D, by decide, block_fit_D, by decide +kernel, block_clear_D⟩
  | E => exact ⟨block_left_seam .E (by decide), block_join_E, by decide, block_fit_E, by decide +kernel, block_clear_E⟩
  | F => exact ⟨block_left_seam .F (by decide), block_join_F, by decide, block_fit_F, by decide +kernel, block_clear_F⟩
  | G => exact ⟨block_left_seam .G (by decide), block_join_G, by decide, block_fit_G, by decide +kernel, block_clear_G⟩
  | H => exact ⟨block_left_seam .H (by decide), block_join_H, by decide, block_fit_H, by decide +kernel, block_clear_H⟩
  | I => exact ⟨block_left_seam .I (by decide), block_join_I, by decide, block_fit_I, by decide +kernel, block_clear_I⟩
  | J => exact ⟨block_left_seam .J (by decide), block_join_J, by decide, block_fit_J, by decide +kernel, block_clear_J⟩
  | K => exact ⟨block_left_seam .K (by decide), block_join_K, by decide, block_fit_K, by decide +kernel, block_clear_K⟩
  | L => exact ⟨block_left_seam .L (by decide), block_join_L, by decide, block_fit_L, by decide +kernel, block_clear_L⟩

theorem block_seamsJoin : blockDesign.SeamsJoin := blockDesign.seamsJoin_of_spacing block_seams

theorem block_rows_ne_nil (T : BlockTable) (hT : blockDesign.table = some T) (b : Block) (p : Nat) :
    (T.data b).row p ≠ [] := by
  intro h
  rw [blockDesign.data_of_table hT] at h
  have hl := congrArg List.length h
  change (blockDesign.blockRow b (p % b.cycle)).length = 0 at hl
  unfold BlockDesign.blockRow at hl
  rw [spatial_length] at hl
  have hc : b.cycle = 3 ∨ b.cycle = 30 := by cases b <;> decide
  have hm := Nat.mod_lt p b.cycle_pos
  have := blockLeft_lt_right b (p % b.cycle) (by omega)
  omega

theorem block_rightNonempty (T : BlockTable) (hT : blockDesign.table = some T) :
    ∀ apps right p, rightBlocks apps = some right → (T.walkRight right p).1.flatten ≠ [] := by
  intro apps right p hr
  cases right with
  | nil => unfold rightBlocks at hr; split at hr <;> simp at hr
  | cons b bs =>
    simp only [BlockTable.walkRight, List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
    exact fun h => absurd h (block_rows_ne_nil T hT b p)

theorem block_leftNonempty (T : BlockTable) (hT : blockDesign.table = some T) :
    ∀ v p, (T.walkLeft (leftBlocks v).reverse p).1.flatten ≠ [] := by
  intro v p
  have hne : (leftBlocks v).reverse ≠ [] := by simp [leftBlocks]
  generalize (leftBlocks v).reverse = bs at hne
  cases bs with
  | nil => exact absurd rfl hne
  | cons b bs =>
    simp only [BlockTable.walkLeft, List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
    exact fun h => absurd h (block_rows_ne_nil T hT b p)

theorem block_design_exists : ∃ (T : BlockTable) (N : Nat), blockDesign.Meets T N := by
  obtain ⟨T, hT⟩ := block_table
  obtain ⟨N, hN⟩ := block_finite T hT
  exact ⟨T, N, ⟨hT, hN, block_leftV, block_seams, block_seamsJoin, block_bOssifier, block_cStart,
    block_movingDataClass, block_rightNonempty T hT, block_leftNonempty T hT⟩⟩

end Rule110
