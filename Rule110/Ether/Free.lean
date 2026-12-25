import Rule110.Fast.CollisionRun
import Rule110.Ether.Parts

namespace Rule110

namespace Free

theorem entry_bang (p : PlacedGlider) : p.kind.gdef.tab[p.t]! = p.entry :=
  GDef.tab_bang (List.getElem?_eq_getElem (by rw [GliderKind.gdef_tab_length]; exact p.ht))

theorem glider_row (p : PlacedGlider) (i : Int) :
    p.row i = if i < p.lo then etherRow (i + p.leftPhase)
      else if i < p.hi then p.entry.2.1.testBit (i - p.lo).toNat else etherRow (i + p.rightPhase) := by
  show p.kind.gdef.rowAt p.t (i - p.d) = _
  simp only [GDef.rowAt, entry_bang, placeRow, etherAt]
  have hlo : p.lo = p.d + p.entry.1 := rfl
  have hhi : p.hi = p.lo + p.entry.2.2 := rfl
  have hl : p.leftPhase = p.kind.gdef.pl + 4 * (p.t : Int) - p.d := rfl
  have hr : p.rightPhase = p.kind.gdef.pr + 4 * (p.t : Int) - p.d := rfl
  by_cases h1 : i < p.lo
  · rw [ite_eq_left h1, ite_eq_left (show i - p.d < p.entry.1 by omega)]
    congr 1; omega
  rw [ite_eq_right h1, ite_eq_right (show ¬ i - p.d < p.entry.1 by omega)]
  by_cases h2 : i < p.hi
  · rw [ite_eq_left h2, ite_eq_left (show i - p.d < p.entry.1 + p.entry.2.2 by omega)]
    congr 1; omega
  · rw [ite_eq_right h2, ite_eq_right (show ¬ i - p.d < p.entry.1 + p.entry.2.2 by omega)]
    congr 1; omega

def Joined : List PlacedGlider → Prop
  | a :: b :: rest => (a.rightPhase - b.leftPhase) % 14 = 0 ∧ Joined (b :: rest)
  | _ => True

def Apart (c : Int) : List PlacedGlider → Prop
  | a :: b :: rest => a.hi + c ≤ b.lo ∧ Apart c (b :: rest)
  | _ => True

theorem cons_row (P : Int) (a b : PlacedGlider) (rest : List PlacedGlider) (i : Int) :
    Crossing.row P (a :: b :: rest) i =
      if i < a.lo then etherRow (i + P)
      else if i < a.hi then a.entry.2.1.testBit (i - a.lo).toNat
      else Crossing.row a.rightPhase (b :: rest) i := rfl

theorem head_row (P : Int) (b : PlacedGlider) (rest : List PlacedGlider) (i : Int) (h : i < b.lo) :
    Crossing.row P (b :: rest) i = etherRow (i + P) := by
  show (if i < b.lo then etherRow (i + P) else _) = _
  rw [ite_eq_left h]

theorem one_row (p : PlacedGlider) : Crossing.row p.leftPhase [p] = p.row := by
  funext i
  rw [glider_row]
  rfl

theorem advance_row (p : PlacedGlider) : evolve 1 p.row = p.advance.row := by
  unfold PlacedGlider.row
  rw [evolve_shift, ← GliderKind.phase p.kind p.t p.ht, ← evolve_add]
  unfold PlacedGlider.advance
  split
  · rename_i h
    show _ = shiftRow (p.kind.gdef.rowAt (p.t + 1)) p.d
    rw [← GliderKind.phase p.kind (p.t + 1) h, Nat.add_comm]
  · rename_i h
    have hT : 1 + p.t = p.kind.returns.T := by have := p.ht; omega
    show _ = shiftRow (p.kind.gdef.rowAt 0) (p.d + p.kind.returns.d)
    rw [← GliderKind.phase p.kind 0 p.kind.returns.pos, hT]
    funext i
    simp only [shiftRow, evolve]
    have e := p.kind.returns.sound (i - p.d)
    rw [GliderKind.config_row] at e
    rw [e]
    congr 1
    omega

theorem cons_left (a b : PlacedGlider) (rest : List PlacedGlider) (i : Int) (h : i < b.lo) :
    Crossing.row a.leftPhase (a :: b :: rest) i = a.row i := by
  rw [cons_row, glider_row, head_row _ b rest i h]

theorem cons_right (a b : PlacedGlider) (rest : List PlacedGlider) (_hab : a.hi ≤ b.lo)
    (hph : (a.rightPhase - b.leftPhase) % 14 = 0) (i : Int) (h : a.hi ≤ i) :
    Crossing.row a.leftPhase (a :: b :: rest) i = Crossing.row b.leftPhase (b :: rest) i := by
  have hhi : a.hi = a.lo + a.entry.2.2 := rfl
  rw [cons_row, ite_eq_right (show ¬ i < a.lo by omega), ite_eq_right (show ¬ i < a.hi by omega)]
  by_cases h1 : i < b.lo
  · rw [head_row _ b rest i h1, head_row _ b rest i h1]
    exact etherRow_congr (by omega)
  · show (if i < b.lo then etherRow (i + a.rightPhase) else _) = (if i < b.lo then etherRow (i + b.leftPhase) else _)
    rw [ite_eq_right h1, ite_eq_right h1]

theorem advanceN_spec (n : Nat) (p : PlacedGlider) :
    (advanceN n p).kind = p.kind ∧ (advanceN n p).t = (p.t + n) % p.kind.returns.T ∧
      (advanceN n p).d = p.d + p.kind.returns.d * (((p.t + n) / p.kind.returns.T : Nat) : Int) := by
  induction n generalizing p with
  | zero =>
    refine ⟨rfl, (Nat.mod_eq_of_lt p.ht).symm, ?_⟩
    simp [advanceN, Nat.div_eq_of_lt p.ht]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih p.advance
    show (advanceN n p.advance).kind = _ ∧ (advanceN n p.advance).t = _ ∧ (advanceN n p.advance).d = _
    have hT := p.kind.returns.pos
    by_cases h : p.t + 1 < p.kind.returns.T
    · have e : p.advance = ⟨p.kind, p.t + 1, h, p.d⟩ := dite_eq_left h
      rw [e] at h1 h2 h3 ⊢
      simp only at h1 h2 h3
      refine ⟨h1, by rw [h2]; congr 1; omega, by rw [h3, show p.t + 1 + n = p.t + (n + 1) by omega]⟩
    · have e : p.advance = ⟨p.kind, 0, p.kind.returns.pos, p.d + p.kind.returns.d⟩ := dite_eq_right h
      rw [e] at h1 h2 h3 ⊢
      have ht : p.t + 1 = p.kind.returns.T := by have := p.ht; omega
      refine ⟨h1, ?_, ?_⟩
      · rw [h2, show p.t + (n + 1) = n + p.kind.returns.T by omega, Nat.add_mod_right]; simp
      · rw [h3, show p.t + (n + 1) = n + p.kind.returns.T by omega, Nat.add_div_right _ hT]
        simp only [Nat.zero_add]; push_cast; rw [Int.mul_add, Int.mul_one]; omega

theorem period_phase (k : GliderKind) : (4 * (k.returns.T : Int) + k.returns.d) % 14 = 0 := by
  cases k <;> decide

theorem advanceN_sides (n : Nat) (p : PlacedGlider) :
    ((advanceN n p).rightPhase - (p.rightPhase + 4 * n)) % 14 = 0 ∧
      ((advanceN n p).leftPhase - (p.leftPhase + 4 * n)) % 14 = 0 := by
  obtain ⟨h1, h2, h3⟩ := advanceN_spec n p
  have hq := congrArg (fun z : Nat => (z : Int)) (Nat.mod_add_div (p.t + n) p.kind.returns.T)
  simp only [Int.natCast_add, Int.natCast_mul] at hq
  generalize (p.t + n) % p.kind.returns.T = r at hq h2
  generalize (p.t + n) / p.kind.returns.T = q at hq h3
  obtain ⟨z, hz⟩ : (14 : Int) ∣ 4 * (p.kind.returns.T : Int) + p.kind.returns.d :=
    Int.dvd_of_emod_eq_zero (period_phase p.kind)
  have hm : 4 * ((p.kind.returns.T : Int) * q) + p.kind.returns.d * q = 14 * (z * q) := by
    rw [← Int.mul_assoc 14, ← hz, Int.add_mul, Int.mul_assoc]
  unfold PlacedGlider.rightPhase PlacedGlider.leftPhase
  rw [h1, h2, h3]
  omega

theorem pair_phase (n : Nat) (a b : PlacedGlider) (h : (a.rightPhase - b.leftPhase) % 14 = 0) :
    ((advanceN n a).rightPhase - (advanceN n b).leftPhase) % 14 = 0 := by
  have x := (advanceN_sides n a).1
  have y := (advanceN_sides n b).2
  omega

theorem joined_advance (n : Nat) : ∀ gs : List PlacedGlider, Joined gs → Joined (gs.map (advanceN n))
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨pair_phase n a b h.1, joined_advance n (b :: rest) h.2⟩

theorem exists_bound : ∀ l : List Int, ∃ W : Int, 0 ≤ W ∧ ∀ x ∈ l, -W ≤ x ∧ x ≤ W
  | [] => ⟨0, by omega, fun _ h => nomatch h⟩
  | y :: l => by
    obtain ⟨W, h0, h⟩ := exists_bound l
    refine ⟨W + y.natAbs, by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := h x hx; omega

def kindNumbers (k : GliderKind) : List Int :=
  [(k.returns.T : Int), k.returns.d] ++ k.gdef.tab.flatMap fun e => [e.1, e.1 + (e.2.2 : Int)]

theorem kinds_bounded : ∃ W : Int, 0 ≤ W ∧ ∀ p : PlacedGlider,
    (p.kind.returns.T : Int) ≤ W ∧ -W ≤ p.kind.returns.d ∧ p.kind.returns.d ≤ W ∧
      -W ≤ p.entry.1 ∧ p.entry.1 + p.entry.2.2 ≤ W := by
  obtain ⟨W, h0, h⟩ := exists_bound (allKinds.flatMap kindNumbers)
  refine ⟨W, h0, fun p => ?_⟩
  have hk : ∀ k : GliderKind, k ∈ allKinds := fun k => by cases k <;> decide
  have mem : ∀ x ∈ kindNumbers p.kind, -W ≤ x ∧ x ≤ W := fun x hx =>
    h x (List.mem_flatMap.mpr ⟨p.kind, hk _, hx⟩)
  have he : p.entry ∈ p.kind.gdef.tab := List.getElem_mem _
  have m : ∀ x ∈ [p.entry.1, p.entry.1 + p.entry.2.2], x ∈ kindNumbers p.kind := fun x hx =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨p.entry, he, hx⟩)
  have a := mem (p.kind.returns.T : Int) (List.mem_append_left _ (by simp))
  have b := mem p.kind.returns.d (List.mem_append_left _ (by simp))
  have c := mem _ (m p.entry.1 (by simp))
  have d := mem _ (m (p.entry.1 + p.entry.2.2) (by simp))
  exact ⟨a.2, b.1, b.2, c.1, d.2⟩

theorem advance_near (W : Int) (_hW0 : 0 ≤ W)
    (hW : ∀ p : PlacedGlider, (p.kind.returns.T : Int) ≤ W ∧ -W ≤ p.kind.returns.d ∧ p.kind.returns.d ≤ W ∧
      -W ≤ p.entry.1 ∧ p.entry.1 + p.entry.2.2 ≤ W) (p : PlacedGlider) :
    p.advance.hi ≤ p.hi + 3 * W ∧ p.lo - 3 * W ≤ p.advance.lo := by
  have x := hW p
  have y := hW p.advance
  have hd : p.advance.d = p.d ∨ p.advance.d = p.d + p.kind.returns.d := by
    unfold PlacedGlider.advance
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have l : ∀ q : PlacedGlider, q.lo = q.d + q.entry.1 := fun _ => rfl
  have r : ∀ q : PlacedGlider, q.hi = q.d + q.entry.1 + q.entry.2.2 := fun _ => rfl
  rw [r, r, l, l]
  omega

theorem chain_step (W : Int) (hW0 : 0 ≤ W)
    (hW : ∀ p : PlacedGlider, (p.kind.returns.T : Int) ≤ W ∧ -W ≤ p.kind.returns.d ∧ p.kind.returns.d ≤ W ∧
      -W ≤ p.entry.1 ∧ p.entry.1 + p.entry.2.2 ≤ W) :
    ∀ (rest : List PlacedGlider) (a : PlacedGlider), Joined (a :: rest) → Apart (3 * W + 2) (a :: rest) →
      Apart (3 * W + 2) ((a :: rest).map PlacedGlider.advance) →
      evolve 1 (Crossing.row a.leftPhase (a :: rest)) =
        Crossing.row a.advance.leftPhase ((a :: rest).map PlacedGlider.advance)
  | [], a, _, _, _ => by
    show evolve 1 (Crossing.row a.leftPhase [a]) = Crossing.row a.advance.leftPhase [a.advance]
    rw [one_row, one_row, advance_row]
  | b :: rest, a, hj, g0, g1 => by
    have ih := chain_step W hW0 hW rest b hj.2 g0.2 g1.2
    have na := advance_near W hW0 hW a
    have nb := advance_near W hW0 hW b
    have h0 : a.hi + (3 * W + 2) ≤ b.lo := g0.1
    have h1 : a.advance.hi + (3 * W + 2) ≤ b.advance.lo := g1.1
    have hph : (a.rightPhase - b.leftPhase) % 14 = 0 := hj.1
    have hph' : (a.advance.rightPhase - b.advance.leftPhase) % 14 = 0 := pair_phase 1 a b hph
    show step (Crossing.row a.leftPhase (a :: b :: rest)) =
      Crossing.row a.advance.leftPhase (a.advance :: b.advance :: rest.map PlacedGlider.advance)
    funext i
    by_cases h : i + 1 < b.lo ∧ i < b.advance.lo
    · rw [cons_left a.advance b.advance _ i h.2, ← advance_row]
      show _ = step a.row i
      simp only [step, cons_left a b rest (i - 1) (by omega), cons_left a b rest i (by omega),
        cons_left a b rest (i + 1) (by omega)]
    · have e : step (Crossing.row b.leftPhase (b :: rest)) =
          Crossing.row b.advance.leftPhase (b.advance :: rest.map PlacedGlider.advance) := ih
      rw [cons_right a.advance b.advance _ (by omega) hph' i (by omega), ← e]
      simp only [step, cons_right a b rest (by omega) hph (i - 1) (by omega),
        cons_right a b rest (by omega) hph i (by omega), cons_right a b rest (by omega) hph (i + 1) (by omega)]

theorem chain_run (W : Int) (hW0 : 0 ≤ W)
    (hW : ∀ p : PlacedGlider, (p.kind.returns.T : Int) ≤ W ∧ -W ≤ p.kind.returns.d ∧ p.kind.returns.d ≤ W ∧
      -W ≤ p.entry.1 ∧ p.entry.1 + p.entry.2.2 ≤ W) (n : Nat) (a : PlacedGlider) (rest : List PlacedGlider)
    (hj : Joined (a :: rest)) (hg : ∀ m, m ≤ n → Apart (3 * W + 2) ((a :: rest).map (advanceN m))) :
    evolve n (Crossing.row a.leftPhase (a :: rest)) =
      Crossing.row (advanceN n a).leftPhase ((a :: rest).map (advanceN n)) := by
  induction n generalizing a rest with
  | zero =>
    have e : (a :: rest).map (advanceN 0) = a :: rest := List.map_id' (a :: rest)
    rw [e]; rfl
  | succ n ih =>
    have e : ∀ m, (a :: rest).map (advanceN (m + 1)) =
        (a.advance :: rest.map PlacedGlider.advance).map (advanceN m) := by
      intro m
      show (a :: rest).map (advanceN (m + 1)) = ((a :: rest).map PlacedGlider.advance).map (advanceN m)
      rw [List.map_map]; rfl
    have g0 : Apart (3 * W + 2) (a :: rest) := by
      have := hg 0 (Nat.zero_le _)
      rwa [show (a :: rest).map (advanceN 0) = a :: rest from List.map_id' (a :: rest)] at this
    have g1 : Apart (3 * W + 2) ((a :: rest).map PlacedGlider.advance) := hg 1 (by omega)
    have hj' : Joined (a.advance :: rest.map PlacedGlider.advance) := joined_advance 1 (a :: rest) hj
    rw [evolve_add n 1, chain_step W hW0 hW rest a hj g0 g1]
    show evolve n (Crossing.row a.advance.leftPhase (a.advance :: rest.map PlacedGlider.advance)) = _
    rw [ih a.advance (rest.map PlacedGlider.advance) hj' (fun m hm => by rw [← e]; exact hg (m + 1) (by omega)), e]
    rfl

theorem abs_mul_le (x y A B : Int) (hx : -A ≤ x ∧ x ≤ A) (hy : -B ≤ y ∧ y ≤ B) :
    -(A * B) ≤ x * y ∧ x * y ≤ A * B := by
  have h := Nat.mul_le_mul (show x.natAbs ≤ A.toNat by omega) (show y.natAbs ≤ B.toNat by omega)
  rw [← Int.natAbs_mul] at h
  have e : ((A.toNat * B.toNat : Nat) : Int) = A * B := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg (show 0 ≤ A by omega), Int.toNat_of_nonneg (show 0 ≤ B by omega)]
  omega

theorem drift (W : Int) (_hW0 : 0 ≤ W)
    (hW : ∀ p : PlacedGlider, (p.kind.returns.T : Int) ≤ W ∧ -W ≤ p.kind.returns.d ∧ p.kind.returns.d ≤ W ∧
      -W ≤ p.entry.1 ∧ p.entry.1 + p.entry.2.2 ≤ W) (p : PlacedGlider) (m : Nat) :
    ∃ E F : Int, (-(3 * (W * W)) ≤ E ∧ E ≤ 3 * (W * W)) ∧ (-(3 * (W * W)) ≤ F ∧ F ≤ 3 * (W * W)) ∧
      (p.kind.returns.T : Int) * (advanceN m p).lo =
        (p.kind.returns.T : Int) * p.lo + p.kind.returns.d * m + E ∧
      (p.kind.returns.T : Int) * (advanceN m p).hi =
        (p.kind.returns.T : Int) * p.hi + p.kind.returns.d * m + F := by
  obtain ⟨a1, a2, a3⟩ := advanceN_spec m p
  have x := hW p
  have y := hW (advanceN m p)
  rw [a1] at y
  have hq := congrArg (fun z : Nat => (z : Int)) (Nat.mod_add_div (p.t + m) p.kind.returns.T)
  simp only [Int.natCast_add, Int.natCast_mul] at hq
  have hr := Nat.mod_lt (p.t + m) p.kind.returns.pos
  have ht := p.ht
  generalize (p.t + m) % p.kind.returns.T = r at hq hr
  generalize (p.t + m) / p.kind.returns.T = q at hq a3
  have key : (p.kind.returns.T : Int) * (p.kind.returns.d * q) =
      p.kind.returns.d * m + p.kind.returns.d * ((p.t : Int) - r) := by
    rw [Int.mul_left_comm, show (p.kind.returns.T : Int) * q = m + ((p.t : Int) - r) by omega, Int.mul_add]
  have s := abs_mul_le p.kind.returns.d ((p.t : Int) - r) W W ⟨x.2.1, x.2.2.1⟩ (by omega)
  have l : ∀ q : PlacedGlider, q.lo = q.d + q.entry.1 := fun _ => rfl
  have h : ∀ q : PlacedGlider, q.hi = q.d + (q.entry.1 + q.entry.2.2) := fun q => by
    show q.d + q.entry.1 + q.entry.2.2 = _; omega
  have u := abs_mul_le (p.kind.returns.T : Int) ((advanceN m p).entry.1 - p.entry.1) W (2 * W)
    (by omega) (by omega)
  have v := abs_mul_le (p.kind.returns.T : Int)
    (((advanceN m p).entry.1 + (advanceN m p).entry.2.2) - (p.entry.1 + p.entry.2.2)) W (2 * W)
    (by omega) (by omega)
  rw [Int.mul_left_comm W 2] at u v
  refine ⟨p.kind.returns.d * ((p.t : Int) - r) + (p.kind.returns.T : Int) * ((advanceN m p).entry.1 - p.entry.1),
    p.kind.returns.d * ((p.t : Int) - r) + (p.kind.returns.T : Int) *
      (((advanceN m p).entry.1 + (advanceN m p).entry.2.2) - (p.entry.1 + p.entry.2.2)),
    by omega, by omega, ?_, ?_⟩
  · rw [l, l, a3]
    simp only [Int.mul_add, Int.mul_sub] at key ⊢
    omega
  · rw [h, h, a3]
    simp only [Int.mul_add, Int.mul_sub] at key ⊢
    omega

theorem cross (S T x x0 y y0 d e m E F : Int) (hx : T * x = T * x0 + e * m + E) (hy : S * y = S * y0 + d * m + F) :
    S * T * (x - y) = S * T * (x0 - y0) + m * (S * e - T * d) + (S * E - T * F) := by
  have h1 : S * T * x = S * (T * x0 + e * m + E) := by rw [Int.mul_assoc, hx]
  have h2 : S * T * y = T * (S * y0 + d * m + F) := by rw [Int.mul_comm S, Int.mul_assoc, hy]
  rw [Int.mul_sub, Int.mul_sub, h1, h2]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
  omega

theorem between_ends (K G0 Gm Gn s m n Em En R B : Int) (hK : 1 ≤ K) (hm : 0 ≤ m) (hmn : m ≤ n)
    (h0 : R ≤ G0) (hn : R ≤ Gn) (em : K * Gm = K * G0 + m * s + Em) (en : K * Gn = K * G0 + n * s + En)
    (bm : -B ≤ Em) (bn : En ≤ B) (hB : 0 ≤ B) : R - 2 * B ≤ Gm := by
  have k0 : K * R ≤ K * G0 := Int.mul_le_mul_of_nonneg_left h0 (by omega)
  have kn : K * R ≤ K * Gn := Int.mul_le_mul_of_nonneg_left hn (by omega)
  have key : K * R - 2 * B ≤ K * Gm := by
    by_cases hs : 0 ≤ s
    · have := Int.mul_nonneg hm hs
      omega
    · have := Int.mul_nonneg (show 0 ≤ n - m by omega) (show 0 ≤ -s by omega)
      rw [Int.mul_neg, Int.sub_mul] at this
      omega
  by_cases h : R - 2 * B ≤ Gm
  · exact h
  have c : K * Gm ≤ K * (R - 2 * B - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_left_comm K 2] at c
  have kb : 1 * B ≤ K * B := Int.mul_le_mul_of_nonneg_right hK hB
  omega

theorem stays_apart (W : Int) (hW0 : 0 ≤ W)
    (hW : ∀ p : PlacedGlider, (p.kind.returns.T : Int) ≤ W ∧ -W ≤ p.kind.returns.d ∧ p.kind.returns.d ≤ W ∧
      -W ≤ p.entry.1 ∧ p.entry.1 + p.entry.2.2 ≤ W) (R : Int) (a b : PlacedGlider) (n : Nat)
    (h0 : a.hi + R ≤ b.lo) (hn : (advanceN n a).hi + R ≤ (advanceN n b).lo) (m : Nat) (hm : m ≤ n) :
    (advanceN m a).hi + (R - 2 * (W * (3 * (W * W)) + W * (3 * (W * W)))) ≤ (advanceN m b).lo := by
  have Ta := a.kind.returns.pos
  have Tb := b.kind.returns.pos
  have wa := (hW a).1
  have wb := (hW b).1
  have gap : ∀ k : Nat, ∃ E : Int,
      (-(W * (3 * (W * W)) + W * (3 * (W * W))) ≤ E ∧ E ≤ W * (3 * (W * W)) + W * (3 * (W * W))) ∧
      (a.kind.returns.T : Int) * (b.kind.returns.T : Int) * ((advanceN k b).lo - (advanceN k a).hi) =
        (a.kind.returns.T : Int) * (b.kind.returns.T : Int) * (b.lo - a.hi) +
          (k : Int) * ((a.kind.returns.T : Int) * b.kind.returns.d - (b.kind.returns.T : Int) * a.kind.returns.d) +
          E := by
    intro k
    obtain ⟨E, -, bE, -, eb, -⟩ := drift W hW0 hW b k
    obtain ⟨-, F, -, bF, -, ea⟩ := drift W hW0 hW a k
    have x := abs_mul_le (a.kind.returns.T : Int) E W (3 * (W * W)) (by omega) bE
    have y := abs_mul_le (b.kind.returns.T : Int) F W (3 * (W * W)) (by omega) bF
    exact ⟨_, by omega, cross _ _ _ _ _ _ _ _ _ _ _ eb ea⟩
  obtain ⟨Em, bm, em⟩ := gap m
  obtain ⟨En, bn, en⟩ := gap n
  have hK : 1 ≤ (a.kind.returns.T : Int) * (b.kind.returns.T : Int) := by
    have := Int.mul_le_mul (show (1 : Int) ≤ a.kind.returns.T by omega) (show (1 : Int) ≤ b.kind.returns.T by omega)
      (by omega) (by omega)
    omega
  have := between_ends _ _ _ _ _ (m : Int) (n : Int) Em En R (W * (3 * (W * W)) + W * (3 * (W * W))) hK
    (by omega) (by omega) (show R ≤ b.lo - a.hi by omega)
    (show R ≤ (advanceN n b).lo - (advanceN n a).hi by omega) em en bm.1 bn.2 (by omega)
  omega

theorem apart_between (W : Int) (hW0 : 0 ≤ W)
    (hW : ∀ p : PlacedGlider, (p.kind.returns.T : Int) ≤ W ∧ -W ≤ p.kind.returns.d ∧ p.kind.returns.d ≤ W ∧
      -W ≤ p.entry.1 ∧ p.entry.1 + p.entry.2.2 ≤ W) (R : Int) (n m : Nat) (hm : m ≤ n) :
    ∀ gs : List PlacedGlider, Apart R gs → Apart R (gs.map (advanceN n)) →
      Apart (R - 2 * (W * (3 * (W * W)) + W * (3 * (W * W)))) (gs.map (advanceN m))
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, h0, hn =>
    ⟨stays_apart W hW0 hW R a b n h0.1 hn.1 m hm, apart_between W hW0 hW R n m hm (b :: rest) h0.2 hn.2⟩

theorem chain_evolve : ∃ room : Int, 0 ≤ room ∧ ∀ (n : Nat) (a : PlacedGlider) (rest : List PlacedGlider),
    Joined (a :: rest) → Apart room (a :: rest) → Apart room ((a :: rest).map (advanceN n)) →
    evolve n (Crossing.row a.leftPhase (a :: rest)) =
      Crossing.row (advanceN n a).leftPhase ((a :: rest).map (advanceN n)) := by
  obtain ⟨W, hW0, hW⟩ := kinds_bounded
  have hWW : 0 ≤ W * (3 * (W * W)) :=
    Int.mul_nonneg hW0 (Int.mul_nonneg (by omega) (Int.mul_nonneg hW0 hW0))
  refine ⟨3 * W + 2 + 2 * (W * (3 * (W * W)) + W * (3 * (W * W))), by omega, fun n a rest hj g gn => ?_⟩
  refine chain_run W hW0 hW n a rest hj (fun m hm => ?_)
  have := apart_between W hW0 hW _ n m hm _ g gn
  rwa [show 3 * W + 2 + 2 * (W * (3 * (W * W)) + W * (3 * (W * W))) -
    2 * (W * (3 * (W * W)) + W * (3 * (W * W))) = 3 * W + 2 by omega] at this

end Free

end Rule110
