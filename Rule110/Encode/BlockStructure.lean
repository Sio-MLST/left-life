import Rule110.Encode.Blocks

namespace Rule110

theorem check_centralBlocks_example :
    centralBlocks [.N, .N, .Y, .N] = [.C, .E, .D, .E, .D, .F, .D, .E, .G] := by decide

theorem check_rightBlocks_example :
    rightBlocks [[.Y, .N], [.N, .Y, .Y, .N], [], []]
      = some [.H, .I, .I, .J, .K, .H, .J, .I, .I, .I, .I, .I, .J, .L, .L, .K] := by decide

theorem check_centralBlocks_head (tape : List Sym) : (centralBlocks tape).head? = some .C := by
  simp [centralBlocks]
theorem check_centralBlocks_last (tape : List Sym) (h : tape ≠ []) : (centralBlocks tape).getLast? = some .G := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h
  cases x <;> simp [centralBlocks, movingDataBlocks, List.getLast?_cons]
theorem check_centralBlocks_length (tape : List Sym) (h : tape ≠ []) : (centralBlocks tape).length = 1 + 2 * tape.length := by
  have hb : ∀ l : List Sym, (movingDataBlocks l).length = 2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons y ys ih => cases y <;> simp [movingDataBlocks, ih] <;> omega
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h
  have hne : (movingDataBlocks (x :: xs)).isEmpty = false := by cases x <;> rfl
  simp [centralBlocks, hne, hb]
  omega

theorem check_leftBlocks_ossifier_count (v : Nat) : (leftBlocks v).count .B = 4 := by
  simp [leftBlocks, List.count_replicate]
theorem check_leftBlocks_length (v : Nat) : (leftBlocks v).length = v + 13 + 11 + 12 + 4 := by
  simp [leftBlocks]

theorem check_rightBlocks_some_of_first_nonempty (a : List Sym) (rest : List (List Sym)) (h : a ≠ []) :
    (rightBlocks (a :: rest)).isSome = true := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h
  cases x <;> simp [rightBlocks, appendantBlocks, List.flatMap_cons]

end Rule110
