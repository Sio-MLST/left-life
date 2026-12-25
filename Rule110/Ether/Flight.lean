import Rule110.Ether.Free

namespace Rule110

namespace Free

def nearB (k : GliderKind) : Bool :=
  (List.range k.returns.T).all fun t =>
    let e := k.gdef.tab[t]!
    let f := k.gdef.tab[if t + 1 < k.returns.T then t + 1 else 0]!
    let s : Int := if t + 1 < k.returns.T then 0 else k.returns.d
    decide (s + f.1 + (f.2.2 : Int) ≤ e.1 + (e.2.2 : Int) + 3 ∧ e.1 - 3 ≤ s + f.1)

theorem near_all (k : GliderKind) : nearB k = true := by
  cases k <;> decide +kernel

theorem advance_one (p : PlacedGlider) : p.advance.hi ≤ p.hi + 3 ∧ p.lo - 3 ≤ p.advance.lo := by
  have h := near_all p.kind
  unfold nearB at h
  rw [List.all_eq_true] at h
  have h := of_decide_eq_true (h p.t (List.mem_range.mpr p.ht))
  have l : ∀ q : PlacedGlider, q.lo = q.d + q.entry.1 := fun _ => rfl
  have r : ∀ q : PlacedGlider, q.hi = q.d + q.entry.1 + q.entry.2.2 := fun _ => rfl
  rw [r, r, l, l, ← entry_bang p.advance, ← entry_bang p]
  by_cases ht : p.t + 1 < p.kind.returns.T
  · have e : p.advance = ⟨p.kind, p.t + 1, ht, p.d⟩ := dite_eq_left ht
    simp only [ite_eq_left ht] at h
    rw [e]
    dsimp only
    omega
  · have e : p.advance = ⟨p.kind, 0, p.kind.returns.pos, p.d + p.kind.returns.d⟩ := dite_eq_right ht
    simp only [ite_eq_right ht] at h
    rw [e]
    dsimp only
    omega

theorem flight_step : ∀ (rest : List PlacedGlider) (a : PlacedGlider), Joined (a :: rest) → Apart 4 (a :: rest) →
    Apart 4 ((a :: rest).map PlacedGlider.advance) →
    evolve 1 (Crossing.row a.leftPhase (a :: rest)) =
      Crossing.row a.advance.leftPhase ((a :: rest).map PlacedGlider.advance)
  | [], a, _, _, _ => by
    show evolve 1 (Crossing.row a.leftPhase [a]) = Crossing.row a.advance.leftPhase [a.advance]
    rw [one_row, one_row, advance_row]
  | b :: rest, a, hj, g0, g1 => by
    have ih := flight_step rest b hj.2 g0.2 g1.2
    have na := advance_one a
    have nb := advance_one b
    have h0 : a.hi + 4 ≤ b.lo := g0.1
    have h1 : a.advance.hi + 4 ≤ b.advance.lo := g1.1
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

theorem flight (n : Nat) (a : PlacedGlider) (rest : List PlacedGlider) (hj : Joined (a :: rest))
    (hg : ∀ m, m ≤ n → Apart 4 ((a :: rest).map (advanceN m))) :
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
    have g0 : Apart 4 (a :: rest) := by
      have := hg 0 (Nat.zero_le _)
      rwa [show (a :: rest).map (advanceN 0) = a :: rest from List.map_id' (a :: rest)] at this
    have g1 : Apart 4 ((a :: rest).map PlacedGlider.advance) := hg 1 (by omega)
    have hj' : Joined (a.advance :: rest.map PlacedGlider.advance) := joined_advance 1 (a :: rest) hj
    rw [evolve_add n 1, flight_step rest a hj g0 g1]
    show evolve n (Crossing.row a.advance.leftPhase (a.advance :: rest.map PlacedGlider.advance)) = _
    rw [ih a.advance (rest.map PlacedGlider.advance) hj' (fun m hm => by rw [← e]; exact hg (m + 1) (by omega)), e]
    rfl

def period (a b : PlacedGlider) : Nat := a.kind.returns.T * b.kind.returns.T

def widening (a b : PlacedGlider) : Int :=
  (a.kind.returns.T : Int) * b.kind.returns.d - (b.kind.returns.T : Int) * a.kind.returns.d

def gap (a b : PlacedGlider) (m : Nat) : Int := (advanceN m b).lo - (advanceN m a).hi

theorem period_pos (a b : PlacedGlider) : 0 < period a b := Nat.mul_pos a.kind.returns.pos b.kind.returns.pos

theorem advanceN_multiple (p : PlacedGlider) (m c : Nat) :
    (advanceN (m + p.kind.returns.T * c) p).lo = (advanceN m p).lo + p.kind.returns.d * c ∧
      (advanceN (m + p.kind.returns.T * c) p).hi = (advanceN m p).hi + p.kind.returns.d * c := by
  obtain ⟨k1, t1, d1⟩ := advanceN_spec m p
  obtain ⟨k2, t2, d2⟩ := advanceN_spec (m + p.kind.returns.T * c) p
  have et : (advanceN (m + p.kind.returns.T * c) p).t = (advanceN m p).t := by
    rw [t1, t2, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  have ed : (advanceN (m + p.kind.returns.T * c) p).d = (advanceN m p).d + p.kind.returns.d * c := by
    rw [d1, d2, ← Nat.add_assoc, Nat.add_mul_div_left _ _ p.kind.returns.pos, Int.natCast_add, Int.mul_add,
      Int.add_assoc]
  have ee : (advanceN (m + p.kind.returns.T * c) p).entry = (advanceN m p).entry := by
    rw [← entry_bang, ← entry_bang, k1, k2, et]
  have l : ∀ q : PlacedGlider, q.lo = q.d + q.entry.1 := fun _ => rfl
  have r : ∀ q : PlacedGlider, q.hi = q.d + q.entry.1 + q.entry.2.2 := fun _ => rfl
  rw [r, r, l, l, ee, ed]
  omega

theorem gap_periods (a b : PlacedGlider) (m q : Nat) :
    gap a b (m + q * period a b) = gap a b m + (q : Int) * widening a b := by
  have ea : m + q * period a b = m + a.kind.returns.T * (b.kind.returns.T * q) := by
    rw [period, Nat.mul_comm q, Nat.mul_assoc]
  have eb : m + q * period a b = m + b.kind.returns.T * (a.kind.returns.T * q) := by
    rw [period, Nat.mul_comm q, Nat.mul_comm a.kind.returns.T, Nat.mul_assoc]
  have x := (advanceN_multiple a m (b.kind.returns.T * q)).2
  have y := (advanceN_multiple b m (a.kind.returns.T * q)).1
  rw [← ea] at x
  rw [← eb] at y
  have w : (q : Int) * widening a b = b.kind.returns.d * ((a.kind.returns.T * q : Nat) : Int) -
      a.kind.returns.d * ((b.kind.returns.T * q : Nat) : Int) := by
    unfold widening
    rw [Int.natCast_mul, Int.natCast_mul]
    simp only [Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  unfold gap
  omega

theorem gap_widening (R : Int) (a b : PlacedGlider) (hs : 0 ≤ widening a b)
    (h : ∀ r, r < period a b → R ≤ gap a b r) (m : Nat) : R ≤ gap a b m := by
  have e := gap_periods a b (m % period a b) (m / period a b)
  rw [Nat.mul_comm (m / _), Nat.mod_add_div] at e
  have x := h _ (Nat.mod_lt m (period_pos a b))
  have y := Int.mul_nonneg (Int.natCast_nonneg (m / period a b)) hs
  omega

theorem gap_closing (R : Int) (a b : PlacedGlider) (n : Nat) (hs : widening a b ≤ 0)
    (h : ∀ r, r ≤ n → n < r + period a b → R ≤ gap a b r) (m : Nat) (hm : m ≤ n) : R ≤ gap a b m := by
  have e := gap_periods a b m ((n - m) / period a b)
  have d := Nat.mod_add_div (n - m) (period a b)
  have l := Nat.mod_lt (n - m) (period_pos a b)
  rw [Nat.mul_comm] at d
  have x := h (m + (n - m) / period a b * period a b) (by omega) (by omega)
  have y := Int.mul_nonneg (Int.natCast_nonneg ((n - m) / period a b)) (show 0 ≤ -widening a b by omega)
  rw [Int.mul_neg] at y
  omega

def Widening (R : Int) : List PlacedGlider → Prop
  | a :: b :: rest =>
    (0 ≤ widening a b ∧ ∀ r, r < period a b → R ≤ gap a b r) ∧ Widening R (b :: rest)
  | _ => True

theorem apart_widening (R : Int) (m : Nat) : ∀ gs : List PlacedGlider, Widening R gs → Apart R (gs.map (advanceN m))
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    refine ⟨?_, apart_widening R m (b :: rest) h.2⟩
    have x := gap_widening R a b h.1.1 h.1.2 m
    unfold gap at x
    omega

theorem flight_widening (n : Nat) (a : PlacedGlider) (rest : List PlacedGlider) (hj : Joined (a :: rest))
    (hw : Widening 4 (a :: rest)) :
    evolve n (Crossing.row a.leftPhase (a :: rest)) =
      Crossing.row (advanceN n a).leftPhase ((a :: rest).map (advanceN n)) :=
  flight n a rest hj (fun m _ => apart_widening 4 m _ hw)

def Flies : List PlacedGlider → Prop
  | [] => True
  | a :: rest => ∀ n, evolve n (Crossing.row a.leftPhase (a :: rest)) =
      Crossing.row (advanceN n a).leftPhase ((a :: rest).map (advanceN n))

theorem advanceN_succ (n : Nat) (p : PlacedGlider) : advanceN (n + 1) p = (advanceN n p).advance := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih p.advance

def wideB (k : GliderKind) : Bool :=
  (List.range k.returns.T).all fun t =>
    let e := k.gdef.tab[t]!
    let f := k.gdef.tab[if t + 1 < k.returns.T then t + 1 else 0]!
    let s : Int := if t + 1 < k.returns.T then 0 else k.returns.d
    decide (2 ≤ e.2.2 ∧ s + f.1 + 1 ≤ e.1 + (e.2.2 : Int) ∧ e.1 + 1 ≤ s + f.1 + (f.2.2 : Int))

def Wide (gs : List PlacedGlider) : Prop := ∀ g ∈ gs, wideB g.kind = true

theorem advance_overlap (p : PlacedGlider) (h : wideB p.kind = true) :
    p.lo + 2 ≤ p.hi ∧ p.advance.lo + 1 ≤ p.hi ∧ p.lo + 1 ≤ p.advance.hi := by
  unfold wideB at h
  rw [List.all_eq_true] at h
  have h := of_decide_eq_true (h p.t (List.mem_range.mpr p.ht))
  have l : ∀ q : PlacedGlider, q.lo = q.d + q.entry.1 := fun _ => rfl
  have r : ∀ q : PlacedGlider, q.hi = q.d + q.entry.1 + q.entry.2.2 := fun _ => rfl
  rw [r, r, l, l, ← entry_bang p.advance, ← entry_bang p]
  by_cases ht : p.t + 1 < p.kind.returns.T
  · have e : p.advance = ⟨p.kind, p.t + 1, ht, p.d⟩ := dite_eq_left ht
    simp only [ite_eq_left ht] at h
    rw [e]
    dsimp only
    omega
  · have e : p.advance = ⟨p.kind, 0, p.kind.returns.pos, p.d + p.kind.returns.d⟩ := dite_eq_right ht
    simp only [ite_eq_right ht] at h
    rw [e]
    dsimp only
    omega

def Steps : List PlacedGlider → Prop
  | a :: b :: rest =>
    (a.hi ≤ b.lo ∧ a.advance.hi ≤ b.advance.lo ∧
      evolve 1 (Crossing.row a.leftPhase [a, b]) = Crossing.row a.advance.leftPhase [a.advance, b.advance]) ∧
    Steps (b :: rest)
  | _ => True

def Sep (a c : PlacedGlider) : Prop :=
  a.hi + 1 ≤ c.lo - 1 ∧ a.advance.hi ≤ c.lo - 1 ∧ a.hi + 1 ≤ c.advance.lo ∧ a.advance.hi ≤ c.advance.lo

instance (a c : PlacedGlider) : Decidable (Sep a c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def Seps : List PlacedGlider → Prop
  | a :: b :: c :: rest => Sep a c ∧ Seps (b :: c :: rest)
  | _ => True

theorem sep_of_wide (a b c : PlacedGlider) (h1 : a.hi ≤ b.lo) (h2 : a.advance.hi ≤ b.advance.lo)
    (h3 : b.hi ≤ c.lo) (h4 : b.advance.hi ≤ c.advance.lo) (k : wideB b.kind = true) : Sep a c := by
  have x := advance_overlap b k
  have y := advance_overlap b.advance (by rw [show b.advance.kind = b.kind from (advanceN_spec 1 b).1]; exact k)
  unfold Sep
  omega

theorem seps_of_wide : ∀ gs : List PlacedGlider, Steps gs → Wide gs → Seps gs
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | [_, _], _, _ => trivial
  | _ :: b :: c :: rest, s, w =>
    ⟨sep_of_wide _ b c s.1.1 s.1.2.1 s.2.1.1 s.2.1.2.1 (w b (List.mem_cons_of_mem _ List.mem_cons_self)),
      seps_of_wide (b :: c :: rest) s.2 (fun g hg => w g (List.mem_cons_of_mem _ hg))⟩

theorem steps_step : ∀ (rest : List PlacedGlider) (a : PlacedGlider), Joined (a :: rest) → Steps (a :: rest) → Seps (a :: rest) →
    evolve 1 (Crossing.row a.leftPhase (a :: rest)) =
      Crossing.row a.advance.leftPhase ((a :: rest).map PlacedGlider.advance)
  | [], a, _, _, _ => by
    show evolve 1 (Crossing.row a.leftPhase [a]) = Crossing.row a.advance.leftPhase [a.advance]
    rw [one_row, one_row, advance_row]
  | [_], _, _, s, _ => s.1.2.2
  | b :: c :: rest, a, hj, s, wd => by
    have ih := steps_step (c :: rest) b hj.2 s.2 wd.2
    have hab : a.hi ≤ b.lo := s.1.1
    have hab' : a.advance.hi ≤ b.advance.lo := s.1.2.1
    have sp : Sep a c := wd.1
    unfold Sep at sp
    have hph : (a.rightPhase - b.leftPhase) % 14 = 0 := hj.1
    have hph' : (a.advance.rightPhase - b.advance.leftPhase) % 14 = 0 := pair_phase 1 a b hph
    have pair : step (Crossing.row a.leftPhase [a, b]) =
        Crossing.row a.advance.leftPhase [a.advance, b.advance] := s.1.2.2
    have e : step (Crossing.row b.leftPhase (b :: c :: rest)) =
        Crossing.row b.advance.leftPhase (b.advance :: c.advance :: rest.map PlacedGlider.advance) := ih
    have near : ∀ i, i < c.lo →
        Crossing.row a.leftPhase (a :: b :: c :: rest) i = Crossing.row a.leftPhase [a, b] i := by
      intro i hi
      by_cases h : i < a.hi
      · rw [cons_left a b _ i (by omega), cons_left a b [] i (by omega)]
      · rw [cons_right a b _ hab hph i (by omega), cons_right a b [] hab hph i (by omega),
          cons_left b c rest i hi, one_row]
    have near' : ∀ i, i < c.advance.lo →
        Crossing.row a.advance.leftPhase (a.advance :: b.advance :: c.advance :: rest.map PlacedGlider.advance) i =
          Crossing.row a.advance.leftPhase [a.advance, b.advance] i := by
      intro i hi
      by_cases h : i < a.advance.hi
      · rw [cons_left a.advance b.advance _ i (by omega), cons_left a.advance b.advance [] i (by omega)]
      · rw [cons_right a.advance b.advance _ hab' hph' i (by omega),
          cons_right a.advance b.advance [] hab' hph' i (by omega),
          cons_left b.advance c.advance _ i hi, one_row]
    show step (Crossing.row a.leftPhase (a :: b :: c :: rest)) =
      Crossing.row a.advance.leftPhase (a.advance :: b.advance :: c.advance :: rest.map PlacedGlider.advance)
    funext i
    by_cases h : i + 1 < c.lo ∧ i < c.advance.lo
    · rw [near' i h.2, ← pair]
      simp only [step, near (i - 1) (by omega), near i (by omega), near (i + 1) (by omega)]
    · rw [cons_right a.advance b.advance _ hab' hph' i (by omega), ← e]
      simp only [step, cons_right a b _ hab hph (i - 1) (by omega),
        cons_right a b _ hab hph i (by omega), cons_right a b _ hab hph (i + 1) (by omega)]

def Always : List PlacedGlider → Prop
  | a :: b :: rest => (∀ m, Steps [advanceN m a, advanceN m b]) ∧ Always (b :: rest)
  | _ => True

theorem steps_of_always (m : Nat) : ∀ gs : List PlacedGlider, Always gs → Steps (gs.map (advanceN m))
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: rest, h => ⟨(h.1 m).1, steps_of_always m (b :: rest) h.2⟩

theorem wide_advance (n : Nat) (gs : List PlacedGlider) (h : Wide gs) : Wide (gs.map (advanceN n)) := by
  intro g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
  rw [(advanceN_spec n p).1]
  exact h p hp

theorem flies_of_always (a : PlacedGlider) (rest : List PlacedGlider) (hj : Joined (a :: rest))
    (h : Always (a :: rest)) (wd : ∀ m, Seps ((a :: rest).map (advanceN m))) : Flies (a :: rest) := by
  intro n
  induction n with
  | zero =>
    have e : (a :: rest).map (advanceN 0) = a :: rest := List.map_id' (a :: rest)
    rw [e]; rfl
  | succ n ih =>
    have e : (a :: rest).map (advanceN (n + 1)) = ((a :: rest).map (advanceN n)).map PlacedGlider.advance := by
      rw [List.map_map]
      exact List.map_congr_left (fun p _ => advanceN_succ n p)
    have one := steps_step (rest.map (advanceN n)) (advanceN n a) (joined_advance n _ hj)
      (steps_of_always n _ h) (wd n)
    rw [e, advanceN_succ, Nat.add_comm n 1, evolve_add 1 n, ih]
    exact one

def PairsFly : List PlacedGlider → Prop
  | a :: b :: rest => (Flies [a, b] ∧ ∀ m, (advanceN m a).hi ≤ (advanceN m b).lo) ∧ PairsFly (b :: rest)
  | _ => True

theorem always_of_pairs : ∀ gs : List PlacedGlider, PairsFly gs → Always gs
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    refine ⟨fun m => ⟨⟨h.1.2 m, ?_, ?_⟩, trivial⟩, always_of_pairs (b :: rest) h.2⟩
    · rw [← advanceN_succ, ← advanceN_succ]; exact h.1.2 (m + 1)
    · have x : evolve m (Crossing.row a.leftPhase [a, b]) =
          Crossing.row (advanceN m a).leftPhase [advanceN m a, advanceN m b] := h.1.1 m
      have y : evolve (m + 1) (Crossing.row a.leftPhase [a, b]) =
          Crossing.row (advanceN (m + 1) a).leftPhase [advanceN (m + 1) a, advanceN (m + 1) b] := h.1.1 (m + 1)
      rw [Nat.add_comm m 1, evolve_add 1 m, x, Nat.add_comm 1 m, advanceN_succ, advanceN_succ] at y
      exact y

theorem flies_of_pairs (a : PlacedGlider) (rest : List PlacedGlider) (hj : Joined (a :: rest))
    (h : PairsFly (a :: rest)) (wd : Wide (a :: rest)) : Flies (a :: rest) :=
  flies_of_always a rest hj (always_of_pairs _ h)
    (fun m => seps_of_wide _ (steps_of_always m _ (always_of_pairs _ h)) (wide_advance m _ wd))

theorem flies_wide (a b : PlacedGlider) (hj : (a.rightPhase - b.leftPhase) % 14 = 0) (hs : 0 ≤ widening a b)
    (h : ∀ r, r < period a b → 4 ≤ gap a b r) : Flies [a, b] :=
  fun n => flight_widening n a [b] ⟨hj, trivial⟩ ⟨⟨hs, h⟩, trivial⟩

def meetB (a b : PlacedGlider) : Bool :=
  decide (a.hi ≤ b.lo) && decide (a.advance.hi ≤ b.advance.lo) &&
    (let lo := min (b.lo - 1) b.advance.lo
     (List.range (max (a.hi + 1) a.advance.hi - lo).toNat).all fun k =>
       step (Crossing.row a.leftPhase [a, b]) (lo + (k : Int)) ==
         Crossing.row a.advance.leftPhase [a.advance, b.advance] (lo + (k : Int)))

theorem meet_steps (a b : PlacedGlider) (hj : (a.rightPhase - b.leftPhase) % 14 = 0) (h : meetB a b = true) :
    Steps [a, b] := by
  unfold meetB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hab, hab'⟩, hw⟩ := h
  have hph' : (a.advance.rightPhase - b.advance.leftPhase) % 14 = 0 := pair_phase 1 a b hj
  refine ⟨⟨hab, hab', ?_⟩, trivial⟩
  show step (Crossing.row a.leftPhase [a, b]) = Crossing.row a.advance.leftPhase [a.advance, b.advance]
  funext i
  by_cases h1 : i + 1 < b.lo ∧ i < b.advance.lo
  · rw [cons_left a.advance b.advance _ i h1.2, ← advance_row]
    show _ = step a.row i
    simp only [step, cons_left a b [] (i - 1) (by omega), cons_left a b [] i (by omega),
      cons_left a b [] (i + 1) (by omega)]
  by_cases h2 : a.hi ≤ i - 1 ∧ a.advance.hi ≤ i
  · rw [cons_right a.advance b.advance [] hab' hph' i h2.2, one_row, ← advance_row]
    show _ = step b.row i
    simp only [step, cons_right a b [] hab hj (i - 1) (by omega),
      cons_right a b [] hab hj i (by omega), cons_right a b [] hab hj (i + 1) (by omega), one_row]
  rw [List.all_eq_true] at hw
  have x := hw (i - min (b.lo - 1) b.advance.lo).toNat (List.mem_range.mpr (by omega))
  rw [show min (b.lo - 1) b.advance.lo + ((i - min (b.lo - 1) b.advance.lo).toNat : Int) = i by omega] at x
  exact eq_of_beq x

def meetsB : Nat → PlacedGlider → PlacedGlider → Bool
  | 0, _, _ => true
  | n + 1, a, b => meetB a b && meetsB n a.advance b.advance

theorem meets_spec : ∀ (n : Nat) (a b : PlacedGlider), meetsB n a b = true →
    ∀ r, r < n → meetB (advanceN r a) (advanceN r b) = true
  | 0, _, _, _, r, hr => absurd hr (Nat.not_lt_zero r)
  | n + 1, a, b, h, r, hr => by
    simp only [meetsB, Bool.and_eq_true] at h
    cases r with
    | zero => exact h.1
    | succ r => exact meets_spec n a.advance b.advance h.2 r (by omega)

def moveBy (x : Int) (g : PlacedGlider) : PlacedGlider := { g with d := g.d + x }

theorem moveBy_lo (x : Int) (g : PlacedGlider) : (moveBy x g).lo = g.lo + x := by
  show g.d + x + g.entry.1 = g.d + g.entry.1 + x
  omega

theorem moveBy_hi (x : Int) (g : PlacedGlider) : (moveBy x g).hi = g.hi + x := by
  show g.d + x + g.entry.1 + (g.entry.2.2 : Int) = g.d + g.entry.1 + (g.entry.2.2 : Int) + x
  omega

theorem moveBy_left (x : Int) (g : PlacedGlider) : (moveBy x g).leftPhase = g.leftPhase - x := by
  show g.kind.gdef.pl + 4 * (g.t : Int) - (g.d + x) = g.kind.gdef.pl + 4 * (g.t : Int) - g.d - x
  omega

theorem moveBy_right (x : Int) (g : PlacedGlider) : (moveBy x g).rightPhase = g.rightPhase - x := by
  show g.kind.gdef.pr + 4 * (g.t : Int) - (g.d + x) = g.kind.gdef.pr + 4 * (g.t : Int) - g.d - x
  omega

theorem moveBy_advance (x : Int) (g : PlacedGlider) : (moveBy x g).advance = moveBy x g.advance := by
  by_cases h : g.t + 1 < g.kind.returns.T
  · have a : (moveBy x g).advance = ⟨g.kind, g.t + 1, h, g.d + x⟩ := dite_eq_left h
    have b : g.advance = ⟨g.kind, g.t + 1, h, g.d⟩ := dite_eq_left h
    rw [a, b]
    rfl
  · have a : (moveBy x g).advance = ⟨g.kind, 0, g.kind.returns.pos, g.d + x + g.kind.returns.d⟩ := dite_eq_right h
    have b : g.advance = ⟨g.kind, 0, g.kind.returns.pos, g.d + g.kind.returns.d⟩ := dite_eq_right h
    rw [a, b]
    show (PlacedGlider.mk _ _ _ _) = PlacedGlider.mk _ _ _ (g.d + g.kind.returns.d + x)
    rw [Int.add_right_comm]

theorem moveBy_advanceN (x : Int) (n : Nat) (g : PlacedGlider) : advanceN n (moveBy x g) = moveBy x (advanceN n g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    show advanceN n (moveBy x g).advance = moveBy x (advanceN n g.advance)
    rw [moveBy_advance, ih]

theorem moveBy_pair (x : Int) (a b : PlacedGlider) :
    Crossing.row (moveBy x a).leftPhase [moveBy x a, moveBy x b] = shiftRow (Crossing.row a.leftPhase [a, b]) x := by
  have one : ∀ (P : Int) (g : PlacedGlider) (i : Int), Crossing.row (P - x) [moveBy x g] i =
      Crossing.row P [g] (i - x) := by
    intro P g i
    show (if i < (moveBy x g).lo then etherRow (i + (P - x)) else
        if i < (moveBy x g).hi then g.entry.2.1.testBit (i - (moveBy x g).lo).toNat
        else etherRow (i + (moveBy x g).rightPhase)) =
      (if i - x < g.lo then etherRow (i - x + P) else
        if i - x < g.hi then g.entry.2.1.testBit (i - x - g.lo).toNat else etherRow (i - x + g.rightPhase))
    have c1 : (i < g.lo + x) = (i - x < g.lo) := propext (by omega)
    have c2 : (i < g.hi + x) = (i - x < g.hi) := propext (by omega)
    rw [moveBy_lo, moveBy_hi, moveBy_right]
    simp only [c1, c2]
    rw [show i + (P - x) = i - x + P by omega,
      show i - (g.lo + x) = i - x - g.lo by omega, show i + (g.rightPhase - x) = i - x + g.rightPhase by omega]
  funext i
  show _ = Crossing.row a.leftPhase [a, b] (i - x)
  rw [cons_row, cons_row, moveBy_lo, moveBy_hi, moveBy_left, moveBy_right, one]
  have c1 : (i < a.lo + x) = (i - x < a.lo) := propext (by omega)
  have c2 : (i < a.hi + x) = (i - x < a.hi) := propext (by omega)
  simp only [c1, c2]
  rw [show i + (a.leftPhase - x) = i - x + a.leftPhase by omega,
    show i - (a.lo + x) = i - x - a.lo by omega]
  rfl

theorem steps_moveBy (x : Int) (a b : PlacedGlider) (h : Steps [a, b]) : Steps [moveBy x a, moveBy x b] := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, trivial⟩
  · rw [moveBy_hi, moveBy_lo]; omega
  · rw [moveBy_advance, moveBy_advance, moveBy_hi, moveBy_lo]; omega
  · rw [moveBy_advance, moveBy_advance, moveBy_pair, moveBy_pair, evolve_shift, h3]

end Free

end Rule110
