import Rule110.Run.Cluster.Margins

namespace Rule110

namespace Hand

open Check Free Clauses Margins

def border (b0 : Int) (t : Nat) : Int := (b0 - 8 * (t : Int)) / 30

def stripOk (b wa : Int) (N t wl wr : Nat) : Bool :=
  let o := (b - 13 - wa).toNat
  let l := (wl >>> o) % 2 ^ 27
  let r := (wr >>> o) % 2 ^ 27
  decide (wa + t ≤ b - 13) && decide (o + 27 + t ≤ N) && ((l >>> 11) % 2 ^ 6 == (r >>> 11) % 2 ^ 6) &&
    (matchF 27 (l % 2 ^ 14 ||| (r >>> 14) <<< 14) % 2 ^ 14 == 0)

def stripLoop (b0 wa : Int) (N : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n + 1, t, wl, wr =>
    stripOk (border b0 t) wa N t wl wr && stripLoop b0 wa N n (t + 1) (bitStep N wl) (bitStep N wr)

def stripB (inp inp' : List PlacedGlider) (Tm : Nat) (b0 : Int) : Bool :=
  let f := Check.frame inp Tm
  let wa := f.a
  let N := f.N
  stripLoop b0 wa N (Tm + 1) 0 (placeBits (leftEther inp) (inp.map Crossing.piece) wa N)
    (placeBits (leftEther inp') (inp'.map Crossing.piece) wa N)

theorem stripLoop_spec (b0 wa : Int) (N : Nat) : ∀ (n t wl wr : Nat), stripLoop b0 wa N n t wl wr = true →
    ∀ k, k < n → stripOk (border b0 (t + k)) wa N (t + k) (bitRun N k wl) (bitRun N k wr) = true
  | 0, _, _, _, _, k, hk => by omega
  | n + 1, t, wl, wr, h, k, hk => by
    simp only [stripLoop, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      have x := stripLoop_spec b0 wa N n (t + 1) _ _ h.2 k (by omega)
      rw [bitRun_succ', bitRun_succ', show t + 1 + k = t + (k + 1) by omega] at x
      exact x

theorem window_bit (inp : List PlacedGlider) (ne : inp ≠ []) (wa : Int) (N t k : Nat) (h1 : t ≤ k) (h2 : k < N - t) :
    (bitRun N t (placeBits (leftEther inp) (inp.map Crossing.piece) wa N)).testBit k =
      evolve t (rowOf inp) (wa + k) := by
  have w : placeBits (leftEther inp) (inp.map Crossing.piece) wa N = bitsOf (rowOf inp) wa N := by
    rw [rowOf_eq inp ne, bitsOf_placeRow]
  have := bitRun_sound (Nat.le_refl _) (holds_bitsOf (rowOf inp) wa N) t k (by omega) h2
  rw [w]
  exact this.symm

theorem strip_at (inp inp' : List PlacedGlider) (ne : inp ≠ []) (ne' : inp' ≠ []) (wa : Int) (N t : Nat) (b : Int)
    (s : stripOk b wa N t (bitRun N t (placeBits (leftEther inp) (inp.map Crossing.piece) wa N))
      (bitRun N t (placeBits (leftEther inp') (inp'.map Crossing.piece) wa N)) = true) :
    (∀ x, b - 2 ≤ x → x ≤ b + 3 → evolve t (rowOf inp) x = evolve t (rowOf inp') x) ∧
    (∀ x, b - 14 < x → x ≤ b →
      spatial (fun y => if y ≤ b then evolve t (rowOf inp) y else evolve t (rowOf inp') y) x 14 ≠ spatialF) := by
  unfold stripOk at s
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at s
  obtain ⟨⟨⟨lo, hi⟩, same⟩, quiet⟩ := s
  generalize ho : (b - 13 - wa).toNat = o at hi same quiet
  have oi : wa + (o : Int) = b - 13 := by omega
  have bitL : ∀ i : Nat, i < 27 →
      ((bitRun N t (placeBits (leftEther inp) (inp.map Crossing.piece) wa N) >>> o) % 2 ^ 27).testBit i =
        evolve t (rowOf inp) (b - 13 + i) := by
    intro i hi'
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, window_bit inp ne wa N t (o + i) (by omega) (by omega)]
    simp only [hi', decide_true, Bool.true_and]
    congr 1
    omega
  have bitR : ∀ i : Nat, i < 27 →
      ((bitRun N t (placeBits (leftEther inp') (inp'.map Crossing.piece) wa N) >>> o) % 2 ^ 27).testBit i =
        evolve t (rowOf inp') (b - 13 + i) := by
    intro i hi'
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, window_bit inp' ne' wa N t (o + i) (by omega) (by omega)]
    simp only [hi', decide_true, Bool.true_and]
    congr 1
    omega
  generalize (bitRun N t (placeBits (leftEther inp) (inp.map Crossing.piece) wa N) >>> o) % 2 ^ 27 = l
    at same quiet bitL
  generalize (bitRun N t (placeBits (leftEther inp') (inp'.map Crossing.piece) wa N) >>> o) % 2 ^ 27 = r
    at same quiet bitR
  constructor
  · intro x x1 x2
    obtain ⟨i, rfl⟩ : ∃ i : Nat, x = b - 13 + (11 + i) := ⟨(x - (b - 2)).toNat, by omega⟩
    have i6 : i < 6 := by omega
    have e := congrArg (fun w => w.testBit i) same
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, i6, decide_true, Bool.true_and] at e
    rw [bitL _ (by omega), bitR _ (by omega)] at e
    simpa using e
  · intro x x1 x2 hs
    obtain ⟨k, rfl⟩ : ∃ k : Nat, x = b - 13 + k := ⟨(x - (b - 13)).toNat, by omega⟩
    have k14 : k < 14 := by omega
    have bad : (matchF 27 (l % 2 ^ 14 ||| (r >>> 14) <<< 14)).testBit k = true := by
      apply matchF_testBit _ _ _ (by omega)
      intro p hp
      obtain ⟨-, lt, ep⟩ := List.mem_zipIdx hp
      simp only [Nat.zero_add, Nat.sub_zero] at lt ep
      have len : spatialF.length = 14 := by decide
      have lt14 : p.2 < 14 := by omega
      have got := congrArg (fun w => w[p.2]?) hs
      simp only [spatial, List.getElem?_map, List.getElem?_range lt14] at got
      rw [List.getElem?_eq_getElem lt, ← ep] at got
      have got := Option.some.inj got
      dsimp only at got
      rw [← got, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases c : k + p.2 < 14
      · have c' : ¬ (14 ≤ k + p.2) := by omega
        simp only [c, c', decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]
        rw [bitL _ (by omega), ite_eq_left (show b - 13 + (k : Int) + Int.ofNat p.2 ≤ b by show _ + (p.2 : Int) ≤ b; omega)]
        congr 1
        show b - 13 + ((k + p.2 : Nat) : Int) = b - 13 + (k : Int) + (p.2 : Int)
        omega
      · have c' : 14 ≤ k + p.2 := by omega
        simp only [c, c', decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or]
        rw [show 14 + (k + p.2 - 14) = k + p.2 by omega, bitR _ (by omega), ite_eq_right (show ¬ (b - 13 + (k : Int) + Int.ofNat p.2 ≤ b) by show ¬ (_ + (p.2 : Int) ≤ b); omega)]
        congr 1
        show b - 13 + ((k + p.2 : Nat) : Int) = b - 13 + (k : Int) + (p.2 : Int)
        omega
    have z := congrArg (fun w => w.testBit k) quiet
    simp only [Nat.testBit_mod_two_pow, k14, decide_true, Bool.true_and, Nat.zero_testBit] at z
    rw [bad] at z
    exact Bool.noConfusion z

theorem near_strip (inp inp' : List PlacedGlider) (ne : inp ≠ []) (ne' : inp' ≠ []) (Tm : Nat) (b0 : Int)
    (h : stripB inp inp' Tm b0 = true) (t : Nat) (ht : t ≤ Tm) :
    (∀ x, border b0 t - 2 ≤ x → x ≤ border b0 t + 3 → evolve t (rowOf inp) x = evolve t (rowOf inp') x) ∧
    (∀ x, border b0 t - 14 < x → x ≤ border b0 t →
      spatial (fun y => if y ≤ border b0 t then evolve t (rowOf inp) y else evolve t (rowOf inp') y) x 14
        ≠ spatialF) := by
  unfold stripB at h
  have s := stripLoop_spec _ _ _ _ _ _ _ h t (by omega)
  rw [Nat.zero_add] at s
  exact strip_at inp inp' ne ne' _ _ t _ s

def goneKind (k : GliderKind) : Bool := decide (k = .A) || decide (k = .A3)

def driftB (k : GliderKind) : Bool :=
  (List.finRange k.returns.T).all fun s => (List.range k.returns.T).all fun r =>
    decide ((Quiet.base k s).lo ≤ (advanceN r (Quiet.base k s)).lo + 16)

theorem drift_A : driftB .A = true ∧ 0 < GliderKind.A.returns.T ∧ 0 ≤ GliderKind.A.returns.d := by decide +kernel

theorem drift_A3 : driftB .A3 = true ∧ 0 < GliderKind.A3.returns.T ∧ 0 ≤ GliderKind.A3.returns.d := by
  decide +kernel

theorem slid_lo (g g0 : PlacedGlider) (e : g = Meeting.slide g.d g0) (t : Nat) :
    (advanceN t g).lo = (advanceN t g0).lo + g.d := by
  have y : advanceN t g = Meeting.slide g.d (advanceN t g0) := by rw [← advanceN_slide, ← e]
  rw [y]
  show (advanceN t g0).d + g.d + (advanceN t g0).entry.1 = (advanceN t g0).d + (advanceN t g0).entry.1 + g.d
  omega

theorem gone_lo (g : PlacedGlider) (h : goneKind g.kind = true) (t : Nat) : g.lo - 16 ≤ (advanceN t g).lo := by
  have key : driftB g.kind = true ∧ 0 < g.kind.returns.T ∧ 0 ≤ g.kind.returns.d := by
    unfold goneKind at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h <;> rw [h]
    · exact drift_A
    · exact drift_A3
  obtain ⟨drift, pos, right⟩ := key
  obtain ⟨s, e⟩ := Quiet.eq_base g g.kind rfl
  have r : (Quiet.base g.kind s).lo ≤ (advanceN (t % g.kind.returns.T) (Quiet.base g.kind s)).lo + 16 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp drift s (List.mem_finRange s)) _
      (List.mem_range.mpr (Nat.mod_lt _ pos)))
  have a := slid_lo g _ e (t % g.kind.returns.T)
  have b : g.lo = (Quiet.base g.kind s).lo + g.d := slid_lo g _ e 0
  have c : (advanceN (t % g.kind.returns.T) g).lo ≤ (advanceN t g).lo := by
    rw [period_slide g t]
    have y : ∀ (X : Int) (p : PlacedGlider), 0 ≤ X → p.lo ≤ (Meeting.slide X p).lo := by
      intro X p hX
      show p.d + p.entry.1 ≤ p.d + X + p.entry.1
      omega
    exact y _ _ (Int.mul_nonneg right (Int.natCast_nonneg _))
  omega

def keptB (g : PlacedGlider) : Bool :=
  decide (30 % g.kind.returns.T = 0) && decide (g.kind.returns.d * ((30 / g.kind.returns.T : Nat) : Int) = -8)

theorem kept_period (g : PlacedGlider) (h : keptB g = true) (n : Nat) :
    advanceN (n + 30) g = Meeting.slide (-8) (advanceN n g) := by
  unfold keptB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [show n + 30 = 30 + n by omega, ← advanceN_then 30 n, period_slide g 30, advanceN_slide, h.1, h.2]
  rfl

def lateB (out : List PlacedGlider) (b0 : Int) (Tm T : Nat) : Bool :=
  decide (T ≤ Tm) && (out.takeWhile fun g => !goneKind g.kind).all keptB &&
    (out.dropWhile fun g => !goneKind g.kind).all (fun g => goneKind g.kind) &&
    (match (out.dropWhile fun g => !goneKind g.kind).head? with
      | some g => decide (border b0 Tm + 56 < g.lo)
      | none => true)

def Periodic (inp : List PlacedGlider) (b0 : Int) (Tm : Nat) : Prop :=
  ∀ t, Tm ≤ t → ∀ x, x ≤ border b0 t + 13 → evolve (t + 30) (rowOf inp) (x - 8) = evolve t (rowOf inp) x

theorem periodic_of {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (m : Meeting T eL eR inp out)
    (b0 : Int) (Tm : Nat) (ok : lateB out b0 Tm T = true) : Periodic inp b0 Tm := by
  unfold lateB at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨le, kept⟩, gone⟩, far⟩ := ok
  intro t ht x hx
  have run : ∀ n, evolve (n + T) (rowOf inp) = rowOf (out.map (advanceN n)) := by
    intro n
    rw [evolve_add, m.run]
    have ne := m.outNonempty
    have fl := m.outFlies
    cases out with
    | nil => exact absurd rfl ne
    | cons a l => exact fl n
  obtain ⟨n, rfl⟩ : ∃ n, t = n + T := ⟨t - T, by omega⟩
  rw [show n + T + 30 = (n + 30) + T by omega, run, run]
  have mono : border b0 (n + T) ≤ border b0 Tm := by unfold border; omega
  have split := List.takeWhile_append_dropWhile (p := fun g => !goneKind g.kind) (l := out)
  have ne := m.outNonempty
  generalize out.takeWhile (fun g => !goneKind g.kind) = K at kept split
  generalize out.dropWhile (fun g => !goneKind g.kind) = G at gone far split
  subst split
  have shift : ∀ a A, (∀ g, g ∈ a :: A → keptB g = true) →
      rowOf ((a :: A).map (advanceN (n + 30))) (x - 8) = rowOf ((a :: A).map (advanceN n)) x := by
    intro a A h
    have e : (a :: A).map (advanceN (n + 30)) = ((a :: A).map (advanceN n)).map (Meeting.slide (-8)) := by
      rw [List.map_map]
      exact List.map_congr_left fun g hg => kept_period g (h g hg) n
    rw [e, rowOf_slide (-8) (by simp)]
    show rowOf _ (x - 8 - -8) = _
    congr 1
    omega
  have kept' := List.all_eq_true.mp kept
  cases G with
  | nil =>
    rw [List.append_nil] at ne ⊢
    cases K with
    | nil => exact absurd rfl ne
    | cons a A => exact shift a A kept'
  | cons c r =>
    have gc : goneKind c.kind = true := List.all_eq_true.mp gone c List.mem_cons_self
    simp only [List.head?_cons, decide_eq_true_eq] at far
    have l1 := gone_lo c gc n
    have l2 := gone_lo c gc (n + 30)
    cases K with
    | nil =>
      simp only [List.nil_append, List.map_cons]
      have row : ∀ (k : Nat) (i : Int), i < (advanceN k c).lo →
          rowOf (advanceN k c :: r.map (advanceN k)) i = etherRow (i + (advanceN k c).leftPhase) :=
        fun k i hi => Free.head_row _ _ _ _ hi
      rw [row _ _ (by omega), row _ _ (by omega)]
      apply etherRow_congr
      have p := (Free.advanceN_sides n c).2
      have q := (Free.advanceN_sides (n + 30) c).2
      omega
    | cons a A =>
      rw [List.map_append, List.map_append, List.map_cons (l := r), List.map_cons (l := r),
        List.map_cons (l := A), List.map_cons (l := A), rowOf_before _ _ _ _ _ (by omega),
        rowOf_before _ _ _ _ _ (by omega)]
      exact shift a A kept'

theorem handover_of {inp inp' : List PlacedGlider} (ne : inp ≠ []) (ne' : inp' ≠ []) (Tm : Nat) (b0 lo hi : Int)
    (first : lo ≤ b0 / 30 ∧ b0 / 30 < hi) (strip : stripB inp inp' (Tm + 30) b0 = true)
    (per : Periodic inp b0 Tm) (per' : Periodic inp' b0 Tm) : Handover inp inp' lo hi (border b0) := by
  have b00 : border b0 0 = b0 / 30 := by simp [border]
  have all : ∀ t,
      (∀ x, border b0 t - 2 ≤ x → x ≤ border b0 t + 3 → evolve t (rowOf inp) x = evolve t (rowOf inp') x) ∧
      (∀ x, border b0 t - 14 < x → x ≤ border b0 t →
        spatial (fun y => if y ≤ border b0 t then evolve t (rowOf inp) y else evolve t (rowOf inp') y) x 14
          ≠ spatialF) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases c : t ≤ Tm + 30
      · exact near_strip inp inp' ne ne' _ b0 strip t c
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 30 := ⟨t - 30, by omega⟩
      have back : border b0 s = border b0 (s + 30) + 8 := by unfold border; omega
      have e : ∀ y, y ≤ border b0 (s + 30) + 13 → evolve (s + 30) (rowOf inp) y = evolve s (rowOf inp) (y + 8) ∧
          evolve (s + 30) (rowOf inp') y = evolve s (rowOf inp') (y + 8) := by
        intro y hy
        have a := per s (by omega) (y + 8) (by omega)
        have b := per' s (by omega) (y + 8) (by omega)
        rw [show y + 8 - 8 = y by omega] at a b
        exact ⟨a, b⟩
      obtain ⟨h1, h2⟩ := ih s (by omega)
      constructor
      · intro x x1 x2
        rw [(e x (by omega)).1, (e x (by omega)).2]
        exact h1 _ (by omega) (by omega)
      · intro x x1 x2 hs
        refine h2 (x + 8) (by omega) (by omega) (Eq.trans ?_ hs)
        unfold spatial
        apply List.map_congr_left
        intro k hk
        have k14 := List.mem_range.mp hk
        have y := e (x + k) (by omega)
        show (if x + 8 + (k : Int) ≤ border b0 s then evolve s (rowOf inp) (x + 8 + (k : Int))
            else evolve s (rowOf inp') (x + 8 + (k : Int))) =
          (if x + (k : Int) ≤ border b0 (s + 30) then evolve (s + 30) (rowOf inp) (x + (k : Int))
            else evolve (s + 30) (rowOf inp') (x + (k : Int)))
        rw [y.1, y.2, show x + 8 + (k : Int) = x + k + 8 by omega]
        by_cases d : x + (k : Int) ≤ border b0 (s + 30)
        · rw [ite_eq_left d, ite_eq_left (by omega)]
        · rw [ite_eq_right d, ite_eq_right (by omega)]
  refine ⟨by omega, by omega, fun t => by unfold border; omega, fun t => (all t).1, fun t => (all t).2⟩

def back (T : Nat) (g : PlacedGlider) : PlacedGlider :=
  let t := (g.t + T * (g.kind.returns.T - 1)) % g.kind.returns.T
  let p : PlacedGlider := ⟨g.kind, t, Nat.mod_lt _ (Nat.zero_lt_of_lt g.ht), 0⟩
  ⟨g.kind, t, Nat.mod_lt _ (Nat.zero_lt_of_lt g.ht), g.d - (advanceN T p).d⟩

def follow (T : Nat) (z : PlacedGlider) (next : List PlacedGlider) : Check.Data :=
  search (back T z :: next) 2000 (done [.A3])

def final (d : Check.Data) : PlacedGlider := Check.glider (d.out.getD 0 (.A3, 0, 0))

def window (T : Nat) (d : Check.Data) : Nat := max T d.T + 30

def start (g : PlacedGlider) : Int :=
  (List.range 30).foldl (fun m r => max m (30 * ((advanceN r g).hi + 2) + 8 * (r : Int))) (30 * (g.hi + 2))

def cut (inp : List PlacedGlider) : Int :=
  match inp.getLast? with
  | some y => start y
  | none => 0

def meetsOk (inp inp' out out' next : List PlacedGlider) (T T' Tm : Nat) (b0 : Int) : Bool :=
  (match inp.getLast?, next.head? with
    | some y, some h => decide (y.hi ≤ b0 / 30) && decide (b0 / 30 < h.lo)
    | _, _ => false) &&
  stripB inp inp' (Tm + 30) b0 && lateB out b0 Tm T && lateB out' b0 Tm T'

theorem hands_meet {T T' : Nat} {eL eR eL' eR' : Nat → Int} {inp next out out' : List PlacedGlider}
    {a0 : List PlacedGlider} (m : Meeting T eL eR inp out) (m' : Meeting T' eL' eR' (a0 ++ next) out')
    (Tm : Nat) (b0 : Int) (ok : meetsOk inp (a0 ++ next) out out' next T T' Tm b0 = true) :
    Clauses.HandsOver inp a0 next := by
  unfold meetsOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨gap, strip⟩, late⟩, late'⟩ := ok
  split at gap
  · rename_i y h hy hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at gap
    exact ⟨y, h, border b0, hy, hh, handover_of m.inNonempty m'.inNonempty Tm b0 _ _ gap strip
      (periodic_of m b0 Tm late) (periodic_of m' b0 Tm late')⟩
  · exact Bool.noConfusion gap

def handB (inp next : List PlacedGlider) (T : Nat) (z : PlacedGlider) (d : Check.Data) : Bool :=
  let a0 := back T z
  meetingB (a0 :: next) d && (d.out.length == 1) && decide ((advanceN T a0).kind = z.kind) &&
    decide ((advanceN T a0).t = z.t) && decide ((advanceN T a0).d = z.d) &&
    meetsOk inp (a0 :: next) [z] [final d] next T d.T (window T d) (cut inp)

theorem hands_checked {T : Nat} {eL eR : Nat → Int} {inp next : List PlacedGlider} {z : PlacedGlider}
    (m : Meeting T eL eR inp [z]) (d : Check.Data) (ok : handB inp next T z d = true) :
    ∃ l, l.map (advanceN T) = [z] ∧ Clauses.HandsOver inp l next := by
  unfold handB at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨run, one⟩, k⟩, t⟩, at'⟩, rest⟩ := ok
  have out : d.out.map Check.glider = [final d] := by
    unfold final
    match e : d.out, one with
    | [c], _ => rfl
  have m' : Meeting d.T (edgeL d) (edgeR d) ([back T z] ++ next) [final d] := by
    have m' := meeting_sound _ _ run (by rw [out]; exact flies_single _) (by rw [out]; exact fun _ => trivial)
    rwa [out] at m'
  have moved : advanceN T (back T z) = z := Meeting.glider_ext _ _ k t at'
  exact ⟨[back T z], by rw [List.map_cons, List.map_nil, moved], hands_meet m m' _ _ rest⟩

def movedB (T : Nat) (z : PlacedGlider) : Bool :=
  let a0 := back T z
  decide ((advanceN T a0).kind = z.kind) && decide ((advanceN T a0).t = z.t) && decide ((advanceN T a0).d = z.d)

theorem moved_all (T : Nat) : ∀ zs : List PlacedGlider, zs.all (movedB T) = true →
    (zs.map (back T)).map (advanceN T) = zs
  | [], _ => rfl
  | z :: zs, h => by
    simp only [List.all_cons, movedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨k, t⟩, e⟩, rest⟩ := h
    rw [List.map_cons, List.map_cons, moved_all T zs rest, Meeting.glider_ext (advanceN T (back T z)) z k t e]

def handsB (inp next : List PlacedGlider) (T : Nat) (pref zs : List PlacedGlider) (d : Check.Data) : Bool :=
  let a0 := zs.map (back T)
  meetingB (a0 ++ next) d && zs.all (movedB T) &&
    meetsOk inp (a0 ++ next) (pref ++ zs) (d.out.map Check.glider) next T d.T (window T d) (cut inp)

theorem fly_one (d : Check.Data) (h : d.out.length = 1) :
    Free.Flies (d.out.map Check.glider) ∧ ∀ n, Free.Apart 0 ((d.out.map Check.glider).map (advanceN n)) := by
  match e : d.out, h with
  | [c], _ => exact ⟨flies_single _, fun _ => trivial⟩

theorem hands_pref {T : Nat} {eL eR : Nat → Int} {inp next pref zs : List PlacedGlider}
    (m : Meeting T eL eR inp (pref ++ zs)) (d : Check.Data)
    (fly : Free.Flies (d.out.map Check.glider) ∧ ∀ n, Free.Apart 0 ((d.out.map Check.glider).map (advanceN n)))
    (ok : handsB inp next T pref zs d = true) :
    ∃ l, l.map (advanceN T) = zs ∧ Clauses.HandsOver inp l next := by
  unfold handsB at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨run, moved⟩, rest⟩ := ok
  have m' := meeting_sound _ _ run fly.1 fly.2
  exact ⟨zs.map (back T), moved_all T zs moved, hands_meet m m' _ _ rest⟩

end Hand

end Rule110
