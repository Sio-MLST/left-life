namespace Rule110

def cumLen (R : List (List Bool)) (j : Nat) : Nat := ((R.take j).map List.length).sum

def cumPos (R : List (List Bool)) : Nat → Nat
  | 0 => 0
  | m + 1 => cumPos R m + (R[m % R.length]!).length

theorem flatten_getD_cum (R : List (List Bool)) (j off : Nat) (hj : j < R.length) (ho : off < (R[j]'hj).length) :
    R.flatten.getD (cumLen R j + off) false = (R[j]'hj).getD off false := by
  induction R generalizing j with
  | nil => simp at hj
  | cons r R ih =>
    cases j with
    | zero =>
      have ho' : off < r.length := ho
      simp only [cumLen, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons,
        List.getD_eq_getElem?_getD, List.getElem_cons_zero]
      rw [List.getElem?_append_left ho']
    | succ j =>
      have hj' : j < R.length := by simpa using hj
      have := ih j hj' (by simpa using ho)
      simp only [cumLen, List.take_succ_cons, List.map_cons, List.sum_cons] at this ⊢
      simp only [List.flatten_cons, List.getD_eq_getElem?_getD, List.getElem_cons_succ] at this ⊢
      rw [show r.length + ((R.take j).map List.length).sum + off
        = r.length + (((R.take j).map List.length).sum + off) by omega]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact this

theorem cumLen_add_lt (R : List (List Bool)) (j off : Nat) (hj : j < R.length) (ho : off < (R[j]'hj).length) :
    cumLen R j + off < R.flatten.length := by
  induction R generalizing j with
  | nil => simp at hj
  | cons r R ih =>
    cases j with
    | zero =>
      have ho' : off < r.length := ho
      simp only [cumLen, List.take_zero, List.map_nil, List.sum_nil, List.flatten_cons, List.length_append]; omega
    | succ j =>
      have := ih j (by simpa using hj) (by simpa using ho)
      simp only [cumLen, List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append] at this ⊢
      omega

theorem cumLen_length (R : List (List Bool)) : cumLen R R.length = R.flatten.length := by
  induction R with
  | nil => simp [cumLen]
  | cons r R ih =>
    simp only [cumLen, List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
      List.length_append] at ih ⊢
    omega

theorem cumLen_succ (R : List (List Bool)) (j : Nat) (hj : j < R.length) :
    cumLen R (j + 1) = cumLen R j + (R[j]'hj).length := by
  induction R generalizing j with
  | nil => simp at hj
  | cons r R ih =>
    cases j with
    | zero => simp [cumLen]
    | succ j =>
      have := ih j (by simpa using hj)
      simp only [cumLen, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ] at this ⊢
      omega

theorem cumPos_mod (R : List (List Bool)) (hU : 0 < R.length) (m : Nat) :
    cumPos R m % R.flatten.length = cumLen R (m % R.length) % R.flatten.length := by
  induction m with
  | zero => simp [cumPos, cumLen]
  | succ m ih =>
    have hj : m % R.length < R.length := Nat.mod_lt _ hU
    have hrow : (R[m % R.length]!) = R[m % R.length]'hj := by simp [getElem!_pos, hj]
    simp only [cumPos, hrow]
    rw [Nat.add_mod, ih, ← Nat.add_mod, ← cumLen_succ R _ hj]
    have hd := Nat.div_add_mod m R.length
    by_cases hl : m % R.length + 1 = R.length
    · rw [hl, cumLen_length]
      have h1 : m + 1 = R.length * (m / R.length + 1) := by rw [Nat.mul_add]; omega
      have : (m + 1) % R.length = 0 := by rw [h1]; exact Nat.mul_mod_right _ _
      rw [this]; simp [cumLen]
    · have h1 : m + 1 = R.length * (m / R.length) + (m % R.length + 1) := by omega
      have : (m + 1) % R.length = m % R.length + 1 := by
        rw [h1, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
      rw [this]

theorem periodic_word (R : List (List Bool)) (hW : 0 < R.flatten.length) (m off : Nat)
    (ho : off < (R[m % R.length]!).length) :
    R.flatten.getD ((cumPos R m + off) % R.flatten.length) false = (R[m % R.length]!).getD off false := by
  have hU : 0 < R.length := by
    cases R with | nil => simp at hW | cons _ _ => simp
  have hj : m % R.length < R.length := Nat.mod_lt _ hU
  have hrow : (R[m % R.length]!) = R[m % R.length]'hj := by simp [getElem!_pos, hj]
  rw [hrow] at ho ⊢
  have hlt := cumLen_add_lt R _ off hj ho
  have : (cumPos R m + off) % R.flatten.length = cumLen R (m % R.length) + off := by
    rw [Nat.add_mod, cumPos_mod R hU, ← Nat.add_mod, Nat.mod_eq_of_lt hlt]
  rw [this]
  exact flatten_getD_cum R _ off hj ho

end Rule110
