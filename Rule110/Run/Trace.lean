import Rule110.Machine.CyclicTag
import Rule110.Machine.Halting
import Rule110.Machine.TmToTag

namespace Rule110

structure Progress where
  step : Nat
  word : List Sym
  last : Int

def Progress.first (tape : List Sym) : Progress := ⟨0, tape, -1⟩

def Progress.accepted (c : Progress) : Bool := c.last == (c.step : Int) - 1

namespace CyclicTagSystem

variable (C : CyclicTagSystem)

def appends (c : Progress) : Bool :=
  decide (c.word.head? = some .Y ∧ C.appendants.getD (c.step % C.appendants.length) [] ≠ [])

def advance (c : Progress) : Option Progress :=
  (C.step (c.step % C.appendants.length) c.word).map fun p =>
    ⟨c.step + 1, p.2, if C.appends c then (c.step : Int) else c.last⟩

def trace (tape : List Sym) : Nat → Option Progress
  | 0 => some (Progress.first tape)
  | n + 1 => (trace tape n).bind C.advance

theorem run_succ : ∀ (n : Nat) (st : Nat × List Sym),
    C.run (n + 1) st = (C.run n st).bind fun p => C.step p.1 p.2
  | 0, (i, w) => by
    show (C.step i w).bind (C.run 0) = C.step i w
    cases C.step i w <;> rfl
  | n + 1, (i, w) => by
    show (C.step i w).bind (C.run (n + 1)) = ((C.step i w).bind (C.run n)).bind fun p => C.step p.1 p.2
    cases C.step i w with
    | none => rfl
    | some t => exact run_succ n t

theorem step_fst (i : Nat) (w : List Sym) (p : Nat × List Sym) (h : C.step i w = some p) :
    p.1 = (i + 1) % C.appendants.length := by
  unfold CyclicTagSystem.step at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> (subst h; rfl)

theorem trace_run (tape : List Sym) :
    ∀ n, (C.trace tape n).map (fun c => (c.step % C.appendants.length, c.word)) = C.run n (0, tape)
  | 0 => by simp [trace, Progress.first, CyclicTagSystem.run]
  | n + 1 => by
    rw [C.run_succ, ← trace_run tape n]
    simp only [trace]
    cases C.trace tape n with
    | none => rfl
    | some c =>
      show (C.advance c).map (fun c => (c.step % C.appendants.length, c.word))
        = C.step (c.step % C.appendants.length) c.word
      unfold advance
      cases h : C.step (c.step % C.appendants.length) c.word with
      | none => rfl
      | some p =>
        have h1 := C.step_fst _ _ p h
        simp only [Option.map_some]
        congr 1
        refine Prod.ext ?_ rfl
        show (c.step + 1) % C.appendants.length = p.1
        rw [h1, Nat.mod_add_mod]

theorem trace_last (tape : List Sym) : ∀ (n : Nat) (c : Progress), C.trace tape n = some c →
    c.step = n ∧ -1 ≤ c.last ∧
      ∀ m, m < n → ∀ d, C.trace tape m = some d → C.appends d = true → (m : Int) ≤ c.last
  | 0, c, h => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, Int.le_refl _, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | n + 1, c, h => by
    simp only [trace] at h
    cases hb : C.trace tape n with
    | none => rw [hb] at h; cases h
    | some b =>
      obtain ⟨hs, hl, hm⟩ := trace_last tape n b hb
      rw [hb, Option.bind_some] at h
      unfold advance at h
      obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨congrArg (· + 1) hs, ?_, fun m hmn d hd ha => ?_⟩
      · show -1 ≤ if C.appends b then (b.step : Int) else b.last
        split <;> omega
      · show (m : Int) ≤ if C.appends b then (b.step : Int) else b.last
        rcases Nat.lt_or_ge m n with hlt | hge
        · have := hm m hlt d hd ha
          split <;> omega
        · have e : m = n := by omega
          subst e
          rw [hb] at hd
          obtain rfl := Option.some.inj hd
          rw [ite_eq_left ha]; omega

theorem trace_some_of_le (tape : List Sym) (n : Nat) (c : Progress) (h : C.trace tape n = some c) :
    ∀ m, m ≤ n → ∃ d, C.trace tape m = some d := by
  induction n generalizing c with
  | zero =>
    intro m hm
    obtain rfl := Nat.le_zero.mp hm
    exact ⟨c, h⟩
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · simp only [trace] at h
      cases hb : C.trace tape n with
      | none => rw [hb] at h; cases h
      | some b => exact ih b hb m (by omega)
    · have e : m = n + 1 := by omega
      exact e ▸ ⟨c, h⟩

end CyclicTagSystem

theorem appends_in_pass (M : TM) (cfg : TMConfig M) (j : Nat) (h : (tagOfTM M cfg).Live (tagTape M cfg) j) :
    ∃ k, k < (cyclicOfTM M cfg).appendants.length ∧
      ∃ r, (cyclicOfTM M cfg).run (j * (cyclicOfTM M cfg).appendants.length + k) (0, cyclicTapeOfTM M cfg)
          = some (k, .Y :: r) ∧ (cyclicOfTM M cfg).appendants.getD k [] ≠ [] := by
  obtain ⟨x, xs, hr, hx⟩ := h
  have hord : ∀ φ, φ ∈ tagOrder M.m (M.t + 2) := tagOrder_complete _ _
  have hlt : (tagOrder M.m (M.t + 2)).idxOf x < (tagOrder M.m (M.t + 2)).length :=
    List.idxOf_lt_length_of_mem (hord x)
  have hP : 0 < (tagOrder M.m (M.t + 2)).length := Nat.zero_lt_of_lt hlt
  have hP' := paddedSize_ge (tagOrder M.m (M.t + 2)).length
  have hL : (cyclicOfTM M cfg).appendants.length = (M.t + 2) * paddedSize (tagOrder M.m (M.t + 2)).length :=
    cyclicOfTag_length _ _ (show 1 ≤ M.t + 2 by omega)
  have hle : paddedSize (tagOrder M.m (M.t + 2)).length ≤ (cyclicOfTM M cfg).appendants.length := by
    rw [hL]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hkL : (tagOrder M.m (M.t + 2)).idxOf x < (cyclicOfTM M cfg).appendants.length := by omega
  have hrun := run_tagRun (tagOfTM M cfg) (tagOrder M.m (M.t + 2)) hord (show 1 ≤ M.t + 2 by omega) rfl hP
    (tagTape M cfg) j (x :: xs) hr
  have hword : ∃ r, encodeTape (tagOrder M.m (M.t + 2)) (x :: xs)
      = List.replicate ((tagOrder M.m (M.t + 2)).idxOf x) .N ++ .Y :: r := by
    refine ⟨List.replicate (paddedSize (tagOrder M.m (M.t + 2)).length - ((tagOrder M.m (M.t + 2)).idxOf x + 1)) .N
      ++ xs.flatMap (encSym (tagOrder M.m (M.t + 2))), ?_⟩
    rw [encodeTape_eq, List.flatMap_cons]
    simp [encSym, encodeSymbol]
  obtain ⟨r, hword⟩ := hword
  have hN := CyclicTagSystem.run_word (cyclicOfTM M cfg) (Nat.zero_lt_of_lt hkL)
    (List.replicate ((tagOrder M.m (M.t + 2)).idxOf x) .N) (.Y :: r) 0 (Nat.zero_lt_of_lt hkL)
  rw [List.length_replicate, Nat.zero_add, Nat.mod_eq_of_lt hkL, CyclicTagSystem.out_replicate_N,
    List.append_nil, ← hword] at hN
  refine ⟨_, hkL, r, ?_, ?_⟩
  · rw [CyclicTagSystem.run_add, hL]
    show ((cyclicOfTag _ _).run _ (0, encodeTape _ _)).bind _ = _
    rw [hrun]
    exact hN
  · show (cyclicOfTM M cfg).app ((tagOrder M.m (M.t + 2)).idxOf x) ≠ []
    rw [cyclicOfTM, app_lt _ _ hlt, List.getElem_idxOf]
    intro e
    have hl := congrArg List.length e
    rw [flatMap_encSym_length _ hord, List.length_nil] at hl
    exact absurd hl (Nat.ne_of_gt (Nat.mul_pos (List.length_pos_iff.mpr hx) (Nat.lt_of_lt_of_le hP hP')))

theorem idle_bound (M : TM) (cfg : TMConfig M) (n : Nat) (c : Progress)
    (hc : (cyclicOfTM M cfg).trace (cyclicTapeOfTM M cfg) n = some c)
    (hlive : ∀ j, j < n / (cyclicOfTM M cfg).appendants.length → (tagOfTM M cfg).Live (tagTape M cfg) j) :
    (c.step : Int) - c.last - 1 < 2 * ((cyclicOfTM M cfg).appendants.length : Int) := by
  obtain ⟨hstep, hlast, hmax⟩ := (cyclicOfTM M cfg).trace_last _ n c hc
  rw [hstep]
  rcases Nat.lt_or_ge n (2 * (cyclicOfTM M cfg).appendants.length) with hn | hn
  · omega
  have hL : 0 < (cyclicOfTM M cfg).appendants.length := by
    have h := cyclicOfTag_length (tagOfTM M cfg) (tagOrder M.m (M.t + 2)) (show 1 ≤ M.t + 2 by omega)
    have hP : 0 < (tagOrder M.m (M.t + 2)).length :=
      List.length_pos_of_mem (tagOrder_complete _ _ (Phi.H cfg.γ))
    have hP' := paddedSize_ge (tagOrder M.m (M.t + 2)).length
    show 0 < (cyclicOfTag _ _).appendants.length
    rw [h]; exact Nat.mul_pos (by omega) (by omega)
  have hq : 2 ≤ n / (cyclicOfTM M cfg).appendants.length := (Nat.le_div_iff_mul_le hL).2 hn
  obtain ⟨j, hj⟩ : ∃ j, n / (cyclicOfTM M cfg).appendants.length = j + 1 := ⟨n / (cyclicOfTM M cfg).appendants.length - 1, by omega⟩
  obtain ⟨k, hk, r, hrun, happ⟩ := appends_in_pass M cfg j (hlive j (by omega))
  have h1 := Nat.div_add_mod n (cyclicOfTM M cfg).appendants.length
  have h2 := Nat.mod_lt n hL
  rw [hj, Nat.mul_succ, Nat.mul_comm] at h1
  have hm : j * (cyclicOfTM M cfg).appendants.length + k < n := by omega
  obtain ⟨d, hd⟩ := (cyclicOfTM M cfg).trace_some_of_le _ n c hc _ (Nat.le_of_lt hm)
  have hds := ((cyclicOfTM M cfg).trace_last _ _ d hd).1
  have htr := (cyclicOfTM M cfg).trace_run (cyclicTapeOfTM M cfg) (j * (cyclicOfTM M cfg).appendants.length + k)
  rw [hd, hrun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at htr
  have ha : (cyclicOfTM M cfg).appends d = true := by
    unfold CyclicTagSystem.appends
    rw [decide_eq_true_eq, htr.1, htr.2]
    exact ⟨rfl, happ⟩
  have := hmax _ hm d hd ha
  omega

theorem appends_often (M : TM) (cfg : TMConfig M) (h : ¬ cfg.Halts) (n : Nat) (c : Progress)
    (hc : (cyclicOfTM M cfg).trace (cyclicTapeOfTM M cfg) n = some c) :
    (c.step : Int) - c.last - 1 < 2 * ((cyclicOfTM M cfg).appendants.length : Int) :=
  idle_bound M cfg n c hc fun j _ => live_while_running M cfg h j

theorem tape_stays_nonempty (M : TM) (cfg : TMConfig M) (h : ¬ cfg.Halts) (n : Nat) :
    ∃ c, (cyclicOfTM M cfg).trace (cyclicTapeOfTM M cfg) n = some c ∧ c.word ≠ [] := by
  have hr : ∀ m, (cyclicOfTM M cfg).run m (0, cyclicTapeOfTM M cfg) ≠ none :=
    fun m e => h ((tm_to_cyclic M cfg).2 ⟨m, e⟩)
  cases ht : (cyclicOfTM M cfg).trace (cyclicTapeOfTM M cfg) n with
  | none =>
    have h1 := (cyclicOfTM M cfg).trace_run (cyclicTapeOfTM M cfg) n
    rw [ht] at h1
    exact absurd h1.symm (hr n)
  | some c =>
    refine ⟨c, rfl, fun hw => hr (n + 1) ?_⟩
    rw [(cyclicOfTM M cfg).run_succ, ← (cyclicOfTM M cfg).trace_run, ht]
    simp [CyclicTagSystem.step, hw]

end Rule110
