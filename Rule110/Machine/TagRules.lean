import Rule110.Machine.TagSystem

namespace Rule110

open Phi

theorem check_tagOfTM_deletion (M : TM) (cfg : TMConfig M) : (tagOfTM M cfg).deletion = M.t + 2 := rfl

theorem symKind_tm {t : Nat} (j : Fin (t + 2)) (h : j.val < t) : symKind t j = .tm ⟨j.val, h⟩ := by
  simp [symKind, h]

theorem symKind_marker {t : Nat} (j : Fin (t + 2)) (h : t ≤ j.val) :
    symKind t j = .leftMarker ∨ symKind t j = .rightMarker := by
  unfold symKind
  rw [dite_eq_right (by omega)]
  split <;> simp

section lengths
variable (M : TM) (cfg : TMConfig M) (i : Fin M.m)

theorem check_tagRule_H_length : (tagRule M cfg (H i)).length = M.t + 2 := by simp [tagRule]
theorem check_tagRule_L_length : (tagRule M cfg (L i)).length = M.t + 2 := by simp [tagRule]
theorem check_tagRule_R_length : (tagRule M cfg (R i)).length = M.t + 2 := by simp [tagRule]
theorem check_tagRule_Rstar_length : (tagRule M cfg (Rstar i)).length = M.t + 2 := by simp [tagRule]

theorem check_tagRule_Hsigma_left_length (j : Fin (M.t + 2)) (h : j.val < M.t) (hd : M.Δ i ⟨j.val, h⟩ = .left) :
    (tagRule M cfg (Hσ i j)).length = (M.t + 2) * ((M.t + 2) - idx (M.Υ i ⟨j.val, h⟩)) + idx j := by
  simp [tagRule, symKind_tm j h, hd]

theorem check_tagRule_Hsigma_right_length (j : Fin (M.t + 2)) (h : j.val < M.t) (hd : M.Δ i ⟨j.val, h⟩ = .right) :
    (tagRule M cfg (Hσ i j)).length = idx j + (M.t + 2) * ((M.t + 2) - idx (M.Υ i ⟨j.val, h⟩)) := by
  simp [tagRule, symKind_tm j h, hd]

theorem check_tagRule_Hsigma_halt (j : Fin (M.t + 2)) (h : j.val < M.t) (hd : M.Δ i ⟨j.val, h⟩ = .halt) :
    tagRule M cfg (Hσ i j) = [] := by
  simp [tagRule, symKind_tm j h, hd]
theorem check_tagRule_Lsigma_halt (j : Fin (M.t + 2)) (h : j.val < M.t) (hd : M.Δ i ⟨j.val, h⟩ = .halt) :
    tagRule M cfg (Lσ i j) = [] := by
  simp [tagRule, symKind_tm j h, hd]
theorem check_tagRule_Rsigma_halt (j : Fin (M.t + 2)) (h : j.val < M.t) (hd : M.Δ i ⟨j.val, h⟩ = .halt) :
    tagRule M cfg (Rσ i j) = [] := by
  simp [tagRule, symKind_tm j h, hd]

theorem check_tagRule_Lsigma_left_length (j : Fin (M.t + 2)) (h : j.val < M.t) (hd : M.Δ i ⟨j.val, h⟩ = .left) :
    (tagRule M cfg (Lσ i j)).length = 1 := by
  simp [tagRule, symKind_tm j h, hd]
theorem check_tagRule_Lsigma_right_length (j : Fin (M.t + 2)) (h : j.val < M.t) (hd : M.Δ i ⟨j.val, h⟩ = .right) :
    (tagRule M cfg (Lσ i j)).length = (M.t + 2) ^ 2 := by
  simp [tagRule, symKind_tm j h, hd]

theorem check_tagRule_Rsigma_left_length (j : Fin (M.t + 2)) (h : j.val < M.t) (hd : M.Δ i ⟨j.val, h⟩ = .left) :
    (tagRule M cfg (Rσ i j)).length = (M.t + 2) ^ 2 := by
  simp [tagRule, symKind_tm j h, hd]
theorem check_tagRule_Rsigma_right_length (j : Fin (M.t + 2)) (h : j.val < M.t) (hd : M.Δ i ⟨j.val, h⟩ = .right) :
    (tagRule M cfg (Rσ i j)).length = 1 := by
  simp [tagRule, symKind_tm j h, hd]

theorem check_tagRule_Lsigma_marker_length (j : Fin (M.t + 2)) (h : M.t ≤ j.val) :
    (tagRule M cfg (Lσ i j)).length = M.t + 2 := by
  rcases symKind_marker j h with hk | hk <;> simp [tagRule, hk]
theorem check_tagRule_Rsigma_marker_length (j : Fin (M.t + 2)) (h : M.t ≤ j.val) :
    (tagRule M cfg (Rσ i j)).length = M.t + 2 := by
  rcases symKind_marker j h with hk | hk <;> simp [tagRule, hk]

end lengths

end Rule110
