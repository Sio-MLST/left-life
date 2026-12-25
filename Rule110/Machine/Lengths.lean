import Rule110.Machine.Halting

namespace Rule110

theorem tagOrder_length (m s : Nat) : (tagOrder m s).length = 4 * m + 3 * m * s := by
  have h : ∀ (f : Fin m → Fin s → Phi m s),
      ((List.finRange m).flatMap (fun i => (List.finRange s).map (f i))).length = m * s := by
    intro f
    have hc : ∀ l : List (Fin m), (l.map fun _ => s).sum = l.length * s := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih => simp [ih, Nat.succ_mul]; omega
    simp [List.length_flatMap, hc]
  simp only [tagOrder, List.length_append, List.length_map, List.length_finRange, h]
  rw [Nat.mul_assoc]; omega

theorem tagOrder_complete (m s : Nat) (φ : Phi m s) : φ ∈ tagOrder m s := by
  cases φ <;> simp [tagOrder, List.mem_flatMap]

theorem paddedSize_dvd_six (n : Nat) : 6 ∣ paddedSize n := Nat.dvd_mul_right 6 _
theorem paddedSize_ge (n : Nat) : n ≤ paddedSize n :=
  Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_right (Nat.lt_mul_div_succ (n + 5) (Nat.succ_pos 5)))
theorem paddedSize_lt (n : Nat) : paddedSize n < n + 6 := by
  unfold paddedSize; omega

theorem encodeSymbol_length (size i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ size) : (encodeSymbol size i).length = size := by
  simp [encodeSymbol]; omega
theorem encodeSymbol_single_Y (size i : Nat) : (encodeSymbol size i).count .Y = 1 := by
  simp [encodeSymbol, List.count_replicate]

theorem cyclicOfTag_length {m s : Nat} (T : TagSystem (Phi m s)) (ord : List (Phi m s)) (hs : 1 ≤ s) :
    (cyclicOfTag T ord).appendants.length = s * paddedSize ord.length := by
  have hge := paddedSize_ge ord.length
  simp only [cyclicOfTag, List.length_append, List.length_map, List.length_replicate]
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.succ_mul]; omega

theorem sum_dvd_of_forall_dvd (d : Nat) : ∀ l : List Nat, (∀ x ∈ l, d ∣ x) → d ∣ l.sum
  | [], _ => Nat.dvd_zero d
  | x :: xs, h => Nat.dvd_add (h x List.mem_cons_self)
      (sum_dvd_of_forall_dvd d xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem cyclicOfTag_appendants_dvd_six {m s : Nat} (T : TagSystem (Phi m s)) (ord : List (Phi m s))
    (hord : ∀ φ, φ ∈ ord) : ∀ a ∈ (cyclicOfTag T ord).appendants, 6 ∣ a.length :=
  fun a ha =>
    have hcode : ∀ ψ : Phi m s,
        (encodeSymbol (paddedSize ord.length) (ord.idxOf ψ + 1)).length = paddedSize ord.length :=
      fun ψ => encodeSymbol_length _ _ (Nat.le_add_left 1 _)
        (Nat.le_trans (List.idxOf_lt_length_of_mem (hord ψ)) (paddedSize_ge _))
    have hempty : ∀ k, a ∈ List.replicate k ([] : List Sym) → 6 ∣ a.length :=
      fun _ h => (List.mem_replicate.1 h).2 ▸ Nat.dvd_zero 6
    match List.mem_append.1 ha with
    | .inr h => hempty _ h
    | .inl h => match List.mem_append.1 h with
      | .inr h => hempty _ h
      | .inl h => match List.mem_map.1 h with
        | ⟨_, _, hφ⟩ => hφ ▸ List.length_flatMap ▸ sum_dvd_of_forall_dvd 6 _ (fun _ hx =>
            match List.mem_map.1 hx with
            | ⟨ψ, _, hψ⟩ => hψ ▸ (hcode ψ).symm ▸ paddedSize_dvd_six _)

theorem encodeTape_length {m s : Nat} (ord tape : List (Phi m s)) (hord : ∀ φ, φ ∈ ord) :
    (encodeTape ord tape).length = paddedSize ord.length * tape.length := by
  induction tape with
  | nil => simp [encodeTape]
  | cons φ rest ih =>
    simp only [encodeTape, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih, encodeSymbol_length _ _ (Nat.le_add_left 1 _)
      (Nat.le_trans (List.idxOf_lt_length_of_mem (hord φ)) (paddedSize_ge _)), List.length_cons, Nat.mul_succ]
    omega

end Rule110
