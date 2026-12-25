import Rule110.Ether.Kinds
import Rule110.Ether.Periodic
import Rule110.Ether.Lattice
import Rule110.Fast.Memo

namespace Rule110

def rowBits (x : Row) (a : Int) (n : Nat) : Nat → Nat := fun s => bitRun n s (bitsOf x a n)

def triKeys (x : Row) : List Int :=
  let B := rowBits x (-40) 100
  (List.range 6).flatMap fun (t : Nat) => (List.range 41).filterMap fun (k : Nat) =>
    let c := -20 + (k : Int)
    if triTopB B (-40) (t + 1) c then some (3 * c - 2 * ((t : Int) + 1)) else none

theorem triKeys_sound (x : Row) (t k : Nat) (ht : t < 6) (hk : k < 41) :
    TriTop x (t + 1) (-20 + (k : Int)) ↔ triTopB (rowBits x (-40) 100) (-40) (t + 1) (-20 + (k : Int)) = true :=
  triTop_iff_bits x (-40) 100 (t + 1) _ (by omega) (by omega)

def rowLeft? (g : GliderKind) : Option Int := ((triKeys g.config.row).filter (· ≤ 0)).max?

def rowRight? (g : GliderKind) : Option Int := ((triKeys g.config.row).filter (0 < ·)).min?

def aKinds : List GliderKind := [.A, .A2, .A3, .A4]

set_option maxRecDepth 100000 in
theorem aRows_found : aKinds.all (fun g => (rowLeft? g).isSome && (rowRight? g).isSome) = true := by
  decide +kernel

theorem triTop_period (x : Row) (T : Nat) (d : Int) (h : ∀ i, evolve T x i = x (i - d)) (t : Nat) (ht : 1 ≤ t)
    (c : Int) : TriTop x (t + T) c ↔ TriTop x t (c - d) := by
  have e : ∀ s i, evolve (s + T) x i = evolve s x (i - d) := by
    intro s i
    rw [evolve_add, show evolve T x = shiftRow x d from funext h, evolve_shift]; rfl
  unfold TriTop
  rw [show t + T + 1 = (t + 1) + T by omega, show t + T + 2 = (t + 2) + T by omega,
    show t + T - 1 = (t - 1) + T by omega]
  simp only [e]
  rw [show c + 1 - d = c - d + 1 by omega, show c + 2 - d = c - d + 2 by omega,
    show c - 1 - d = c - d - 1 by omega, show c + 3 - d = c - d + 3 by omega]

theorem triTop_periods (x : Row) (T : Nat) (d : Int) (h : ∀ i, evolve T x i = x (i - d)) (t : Nat) (ht : 1 ≤ t)
    (k : Nat) (c : Int) : TriTop x (t + T * k) c ↔ TriTop x t (c - d * k) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, triTop_period x T d h _ (by omega), ih,
      show ((k + 1 : Nat) : Int) = (k : Int) + 1 from rfl, Int.mul_add, Int.mul_one,
      show c - d - d * (k : Int) = c - (d * (k : Int) + d) by omega]

theorem triTop_reduce {g : GliderKind} (r : Returns g) (t : Nat) (c : Int) (h : TriTop g.config.row t c) :
    ∃ s k : Nat, 1 ≤ s ∧ s ≤ r.T ∧ t = s + r.T * k ∧ TriTop g.config.row s (c - r.d * k) := by
  have ht : 1 ≤ t := by
    refine Nat.one_le_iff_ne_zero.mpr fun e => ?_
    subst e
    have h1 := h.2.1
    have h2 := h.2.2.2.2.2.2.2.2
    rw [show (0 : Nat) - 1 = 0 from rfl, h1] at h2
    cases h2
  have hp := r.pos
  have h1 := Nat.mod_lt (t - 1) hp
  have h2 := Nat.div_add_mod (t - 1) r.T
  have e : t = (t - 1) % r.T + 1 + r.T * ((t - 1) / r.T) := by omega
  refine ⟨_, _, Nat.le_add_left 1 _, by omega, e, ?_⟩
  exact (triTop_periods _ r.T r.d r.sound _ (Nat.le_add_left 1 _) _ c).1 (e ▸ h)

theorem etherCell_triTop : ∀ k < 14, (etherCell (k + 13) && !etherCell k && !etherCell (k + 1) &&
    !etherCell (k + 2) && etherCell (k + 3)) = true → k = 0 := by decide +kernel

theorem triTop_ether (x : Row) (t : Nat) (c ph : Int)
    (he : ∀ i, c - 1 ≤ i → i ≤ c + 3 → evolve t x i = etherRow (i + ph + 4 * t))
    (h : TriTop x t c) : (c + ph + 4 * t) % 14 = 0 := by
  obtain ⟨h0, h1, h2, hm, h3, -⟩ := h
  rw [he _ (by omega) (by omega)] at h0 h1 h2 hm h3
  have e : ∀ j : Nat, etherRow (c - 1 + ph + 4 * t + j) = etherCell (((c + ph + 4 * t) % 14).toNat + 13 + j) := by
    intro j
    rw [etherRow_add]
    unfold etherCell
    congr 1
    omega
  have em := e 0
  have e0 := e 1
  have e1 := e 2
  have e2 := e 3
  have e3 := e 4
  rw [show c - 1 + ph + 4 * (t : Int) + ((0 : Nat) : Int) = c - 1 + ph + 4 * t by omega] at em
  rw [show c - 1 + ph + 4 * (t : Int) + ((1 : Nat) : Int) = c + ph + 4 * t by omega] at e0
  rw [show c - 1 + ph + 4 * (t : Int) + ((2 : Nat) : Int) = c + 1 + ph + 4 * t by omega] at e1
  rw [show c - 1 + ph + 4 * (t : Int) + ((3 : Nat) : Int) = c + 2 + ph + 4 * t by omega] at e2
  rw [show c - 1 + ph + 4 * (t : Int) + ((4 : Nat) : Int) = c + 3 + ph + 4 * t by omega] at e3
  have p : ∀ j : Nat, etherCell (((c + ph + 4 * t) % 14).toNat + 14 + j)
      = etherCell (((c + ph + 4 * t) % 14).toNat + j) := by
    intro j
    unfold etherCell
    congr 1
    omega
  have k := etherCell_triTop ((c + ph + 4 * t) % 14).toNat (by omega) (by
    have q0 := (p 0).symm.trans (e0.symm.trans h0)
    have q1 := (p 1).symm.trans (e1.symm.trans h1)
    have q2 := (p 2).symm.trans (e2.symm.trans h2)
    have q3 := (p 3).symm.trans (e3.symm.trans h3)
    have qm := em.symm.trans hm
    simp only [Nat.add_zero] at q0 qm
    simp only [qm, q0, q1, q2, q3, Bool.not_false, Bool.and_true])
  omega

theorem triTop_left_ether (g : GliderKind) (t : Nat) (c : Int) (hc : c + 3 + t < 0) (h : TriTop g.config.row t c) :
    (c + g.word.pl + 4 * t) % 14 = 0 := by
  refine triTop_ether _ t c _ (fun i _ hi => ?_) h
  rw [evolve_agree_left (y := etherAt g.word.pl) (L := 0) (fun j hj => show g.config.row j = _ from glider_left _ _ _ _ hj) t i (by omega),
    evolve_etherAt]

theorem triTop_right_ether (g : GliderKind) (t : Nat) (c : Int) (hc : (g.word.k : Int) + t ≤ c - 1)
    (h : TriTop g.config.row t c) : (c + g.word.pr + 4 * t) % 14 = 0 := by
  refine triTop_ether _ t c _ (fun i hi _ => ?_) h
  rw [evolve_agree_right (y := etherAt g.word.pr) (R := g.word.k) (fun j hj => show g.config.row j = _ from glider_right _ _ _ _ hj) t i
    (by omega), evolve_etherAt]

theorem aRows_bound : aKinds.all (fun g => (rowLeft? g).all (fun v => decide (-36 ≤ v)) &&
    (rowRight? g).all (fun v => decide (v ≤ 36))) = true := by decide +kernel

theorem mem_triKeys (x : Row) (t : Nat) (c : Int) (ht : t < 6) (h1 : -20 ≤ c) (h2 : c ≤ 20)
    (h : TriTop x (t + 1) c) : 3 * c - 2 * ((t : Int) + 1) ∈ triKeys x := by
  unfold triKeys
  have hk : (c + 20).toNat < 41 := by omega
  have e : -20 + (((c + 20).toNat : Nat) : Int) = c := by omega
  refine List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, List.mem_filterMap.mpr ⟨_, List.mem_range.mpr hk, ?_⟩⟩
  have hb := (triKeys_sound x t _ ht hk).1 (by rw [e]; exact h)
  rw [e] at hb
  simp only [e, hb, ite_true]

theorem aKinds_key (g : GliderKind) (hg : g ∈ aKinds) (t : Nat) (c : Int) (h : TriTop g.config.row (t + 1) c) :
    ∃ s : Nat, s < 3 ∧ ∃ c' : Int, TriTop g.config.row (s + 1) c' ∧
      3 * c' - 2 * ((s : Int) + 1) = 3 * c - 2 * ((t : Int) + 1) := by
  have hr : g.returns.T = 3 ∧ g.returns.d = 2 := by
    simp only [aKinds, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨s, k, h1, h2, e, h'⟩ := triTop_reduce g.returns (t + 1) c h
  rw [hr.1] at h2 e
  rw [hr.2] at h'
  refine ⟨s - 1, by omega, c - 2 * k, by rwa [show s - 1 + 1 = s by omega], by omega⟩

theorem rowLeft_nearest (g : GliderKind) (hg : g ∈ aKinds) (v : Int) (hv : rowLeft? g = some v)
    (t : Nat) (c : Int) (h : TriTop g.config.row (t + 1) c) (hl : 3 * c - 2 * ((t : Int) + 1) ≤ 0) :
    3 * c - 2 * ((t : Int) + 1) ≤ v := by
  have hb := List.all_eq_true.mp aRows_bound g hg
  rw [Bool.and_eq_true, hv] at hb
  have hv1 : -36 ≤ v := of_decide_eq_true hb.1
  obtain ⟨s, hs, c', h', e⟩ := aKinds_key g hg t c h
  refine Int.not_lt.mp fun hlt => ?_
  have hm := mem_triKeys _ s c' (by omega) (by omega) (by omega) h'
  have := (List.max?_eq_some_iff.mp hv).2 _ (List.mem_filter.mpr ⟨hm, decide_eq_true (by omega)⟩)
  omega

theorem rowRight_nearest (g : GliderKind) (hg : g ∈ aKinds) (v : Int) (hv : rowRight? g = some v)
    (t : Nat) (c : Int) (h : TriTop g.config.row (t + 1) c) (hr : 0 < 3 * c - 2 * ((t : Int) + 1)) :
    v ≤ 3 * c - 2 * ((t : Int) + 1) := by
  have hb := List.all_eq_true.mp aRows_bound g hg
  rw [Bool.and_eq_true, hv] at hb
  have hv1 : v ≤ 36 := of_decide_eq_true hb.2
  obtain ⟨s, hs, c', h', e⟩ := aKinds_key g hg t c h
  refine Int.not_lt.mp fun hlt => ?_
  have hm := mem_triKeys _ s c' (by omega) (by omega) (by omega) h'
  have := (List.min?_eq_some_iff.mp hv).2 _ (List.mem_filter.mpr ⟨hm, decide_eq_true (by omega)⟩)
  omega

memo ebarTrace : List Nat :=
  bitTrace 300 (GliderKind.Ebar.returns.T + 3) (bitsOf GliderKind.Ebar.config.row (-120) 300)

def ebarRows : Nat → Nat := cachedRun ebarTrace 300 (bitsOf GliderKind.Ebar.config.row (-120) 300)

theorem ebarRows_eq : ebarRows = rowBits GliderKind.Ebar.config.row (-120) 300 := cachedRun_eq ebarTrace_eq

theorem ebar_tri (t : Nat) (c : Int) (h1 : -120 + t + 2 ≤ c - 1) (h2 : c + 3 + t + 2 < 180) :
    TriTop GliderKind.Ebar.config.row t c ↔ triTopB ebarRows (-120) t c = true := by
  rw [ebarRows_eq]; exact triTop_iff_bits _ _ _ _ _ h1 h2

def ebarTops (ph : Int) : List (Int × Int × Int) :=
  let T := GliderKind.Ebar.returns.T; let d := GliderKind.Ebar.returns.d
  (List.range T).flatMap fun (t : Nat) => (List.range 150).filterMap fun (k : Nat) =>
    let c := -40 + (k : Int); let s := (t : Int) + 1
    if (c + ph + 4 * s) % 14 == 0 && triTopB ebarRows (-120) (t + 1) c then some ((T : Int) * c - d * s, 3 * c - 2 * s, c)
    else none

def deepest (better : Int → Int → Bool) (l : List (Int × Int × Int)) : Option (Int × Int × Int) :=
  l.foldl (fun b a => match b with | none => some a | some b => if better a.1 b.1 then some a else some b) none

theorem deepest_foldl (better : Int → Int → Bool) (R : Int → Int → Prop) (refl : ∀ a, R a a)
    (trans : ∀ a b c, R a b → R b c → R a c) (ht : ∀ a b, better a b = true → R b a)
    (hf : ∀ a b, better a b = false → R a b) (v : Int × Int × Int) :
    ∀ (l : List (Int × Int × Int)) (b : Int × Int × Int),
      l.foldl (fun b a => match b with | none => some a | some b => if better a.1 b.1 then some a else some b)
        (some b) = some v → R b.1 v.1 ∧ ∀ a ∈ l, R a.1 v.1
  | [], b, h => by
    obtain rfl := Option.some.inj h
    exact ⟨refl _, fun a ha => absurd ha List.not_mem_nil⟩
  | x :: l, b, h => by
    rw [List.foldl_cons] at h
    cases hb : better x.1 b.1 with
    | true =>
      simp only [hb, ite_true] at h
      obtain ⟨h1, h2⟩ := deepest_foldl better R refl trans ht hf v l x h
      refine ⟨trans _ _ _ (ht _ _ hb) h1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h1
      · exact h2 a ha
    | false =>
      simp only [hb, Bool.false_eq_true, ite_false] at h
      obtain ⟨h1, h2⟩ := deepest_foldl better R refl trans ht hf v l b h
      refine ⟨h1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact trans _ _ _ (hf _ _ hb) h1
      · exact h2 a ha

theorem deepest_best (better : Int → Int → Bool) (R : Int → Int → Prop) (refl : ∀ a, R a a)
    (trans : ∀ a b c, R a b → R b c → R a c) (ht : ∀ a b, better a b = true → R b a)
    (hf : ∀ a b, better a b = false → R a b) (l : List (Int × Int × Int)) (v : Int × Int × Int)
    (h : deepest better l = some v) : ∀ a ∈ l, R a.1 v.1 := by
  cases l with
  | nil => exact fun a ha => absurd ha List.not_mem_nil
  | cons x l =>
    unfold deepest at h
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := deepest_foldl better R refl trans ht hf v l x h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1
    · exact h2 a ha

def ebarLeftTop? : Option (Int × Int × Int) := deepest (· > ·) (ebarTops GliderKind.Ebar.word.pl)

def ebarRightTop? : Option (Int × Int × Int) := deepest (· < ·) (ebarTops GliderKind.Ebar.word.pr)

memo ebarLeftLit : Option (Int × Int × Int) := ebarLeftTop?

memo ebarRightLit : Option (Int × Int × Int) := ebarRightTop?

theorem ebarTops_found : ebarLeftTop?.isSome ∧ ebarRightTop?.isSome := by
  rw [← ebarLeftLit_eq, ← ebarRightLit_eq]; decide +kernel

theorem ebarTops_bound : ebarLeftLit.all (fun v => decide (-900 ≤ v.1)) = true ∧
    ebarRightLit.all (fun v => decide (v.1 ≤ 3000)) = true := by decide +kernel

theorem mem_ebarTops (ph : Int) (s : Nat) (c : Int) (h1 : 1 ≤ s) (h2 : s ≤ 30) (hc1 : -40 ≤ c) (hc2 : c < 110)
    (h : TriTop GliderKind.Ebar.config.row s c) (hp : (c + ph + 4 * (s : Int)) % 14 = 0) :
    ((30 : Int) * c - (-8) * (s : Int), 3 * c - 2 * (s : Int), c) ∈ ebarTops ph := by
  have hT : GliderKind.Ebar.returns.T = 30 := rfl
  have hd : GliderKind.Ebar.returns.d = -8 := rfl
  have hk : (c + 40).toNat < 150 := by omega
  have e : -40 + (((c + 40).toNat : Nat) : Int) = c := by omega
  have es : (((s - 1 : Nat)) : Int) + 1 = s := by omega
  have en : s - 1 + 1 = s := by omega
  have hb := (ebar_tri s c (by omega) (by omega)).1 h
  unfold ebarTops
  refine List.mem_flatMap.mpr ⟨s - 1, List.mem_range.mpr (by omega),
    List.mem_filterMap.mpr ⟨_, List.mem_range.mpr hk, ?_⟩⟩
  simp only [e, es, en, hb, hp, hT, hd, beq_self_eq_true, Bool.and_self, ite_true]
  rfl

theorem ebarLeftTop_nearest (v : Int × Int × Int) (hv : ebarLeftTop? = some v) (s : Nat) (c : Int)
    (h : TriTop GliderKind.Ebar.config.row s c) (hp : (c + GliderKind.Ebar.word.pl + 4 * (s : Int)) % 14 = 0) :
    (GliderKind.Ebar.returns.T : Int) * c - GliderKind.Ebar.returns.d * s ≤ v.1 := by
  have hT : GliderKind.Ebar.returns.T = 30 := rfl
  have hd : GliderKind.Ebar.returns.d = -8 := rfl
  have hv1 : -900 ≤ v.1 := by
    have := ebarTops_bound.1
    rw [ebarLeftLit_eq, hv] at this
    exact of_decide_eq_true this
  obtain ⟨r, k, h1, h2, e, h'⟩ := triTop_reduce GliderKind.Ebar.returns s c h
  rw [hT] at h2 e
  rw [hd] at h'
  rw [hT, hd]
  have hp' : (c - -8 * (k : Int) + GliderKind.Ebar.word.pl + 4 * (r : Int)) % 14 = 0 := by omega
  have hsc : ((30 : Nat) : Int) * c - -8 * (s : Int) = 30 * (c - -8 * (k : Int)) - -8 * (r : Int) := by omega
  rw [hsc]
  generalize c - -8 * (k : Int) = c' at h' hp' ⊢
  rcases Int.lt_or_le c' (-40) with hc | hc
  · omega
  rcases Int.lt_or_le c' 110 with hc2 | hc2
  · exact deepest_best (· > ·) (· ≤ ·) Int.le_refl (fun _ _ _ => Int.le_trans)
      (fun a b hb => by have := of_decide_eq_true hb; omega)
      (fun a b hb => by have := of_decide_eq_false hb; omega) _ v hv _ (mem_ebarTops _ r c' h1 h2 hc hc2 h' hp')
  · have hr := triTop_right_ether .Ebar r c' (by show ((7 : Nat) : Int) + r ≤ c' - 1; omega) h'
    have e1 : GliderKind.Ebar.word.pl = 12 := rfl
    have e2 : GliderKind.Ebar.word.pr = 5 := rfl
    omega

theorem ebarRightTop_nearest (v : Int × Int × Int) (hv : ebarRightTop? = some v) (s : Nat) (c : Int)
    (h : TriTop GliderKind.Ebar.config.row s c) (hp : (c + GliderKind.Ebar.word.pr + 4 * (s : Int)) % 14 = 0) :
    v.1 ≤ (GliderKind.Ebar.returns.T : Int) * c - GliderKind.Ebar.returns.d * s := by
  have hT : GliderKind.Ebar.returns.T = 30 := rfl
  have hd : GliderKind.Ebar.returns.d = -8 := rfl
  have hv1 : v.1 ≤ 3000 := by
    have := ebarTops_bound.2
    rw [ebarRightLit_eq, hv] at this
    exact of_decide_eq_true this
  obtain ⟨r, k, h1, h2, e, h'⟩ := triTop_reduce GliderKind.Ebar.returns s c h
  rw [hT] at h2 e
  rw [hd] at h'
  rw [hT, hd]
  have hp' : (c - -8 * (k : Int) + GliderKind.Ebar.word.pr + 4 * (r : Int)) % 14 = 0 := by omega
  have hsc : ((30 : Nat) : Int) * c - -8 * (s : Int) = 30 * (c - -8 * (k : Int)) - -8 * (r : Int) := by omega
  rw [hsc]
  generalize c - -8 * (k : Int) = c' at h' hp' ⊢
  rcases Int.lt_or_le c' 110 with hc2 | hc2
  · rcases Int.lt_or_le c' (-40) with hc | hc
    · have hl := triTop_left_ether .Ebar r c' (by omega) h'
      have e1 : GliderKind.Ebar.word.pl = 12 := rfl
      have e2 : GliderKind.Ebar.word.pr = 5 := rfl
      omega
    · exact deepest_best (· < ·) (fun a b => b ≤ a) Int.le_refl (fun _ _ _ h1 h2 => Int.le_trans h2 h1)
        (fun a b hb => by have := of_decide_eq_true hb; omega)
        (fun a b hb => by have := of_decide_eq_false hb; omega) _ v hv _ (mem_ebarTops _ r c' h1 h2 hc hc2 h' hp')
  · omega

memo eTrace : List Nat := bitTrace 300 (GliderKind.E.returns.T + 3) (bitsOf GliderKind.E.config.row (-120) 300)

def kindRows (g : GliderKind) : Nat → Nat := rowBits g.config.row (-120) 300

def eRows : Nat → Nat := cachedRun eTrace 300 (bitsOf GliderKind.E.config.row (-120) 300)

theorem eRows_eq : eRows = kindRows .E := cachedRun_eq eTrace_eq

def ebarRowLeftOf : Int := (ebarLeftLit.get (ebarLeftLit_eq ▸ ebarTops_found.1)).2.1
def ebarRowRightOf : Int := (ebarRightLit.get (ebarRightLit_eq ▸ ebarTops_found.2)).2.1
def ebarColMove (k : Int) (v : Int × Int × Int) : Int := v.2.2 + k * GliderKind.A.returns.d

def ebarColLeftOf : Int := ebarColMove (1 - 4) (ebarLeftLit.get (ebarLeftLit_eq ▸ ebarTops_found.1))
def ebarColRightOf : Int := ebarColMove 1 (ebarRightLit.get (ebarRightLit_eq ▸ ebarTops_found.2))

def EbarMovedTri (k : Int) (v : Int × Int × Int) : Prop :=
  ∃ t : Nat, (t : Int) = (3 * v.2.2 - v.2.1) / 2 + GliderKind.Ebar.returns.T + k * GliderKind.A.returns.T ∧
    TriTop GliderKind.Ebar.config.row t (ebarColMove k v + GliderKind.Ebar.returns.d)

def ebarMovedB (k : Int) (v : Int × Int × Int) : Bool :=
  let t := (3 * v.2.2 - v.2.1) / 2 + GliderKind.Ebar.returns.T + k * GliderKind.A.returns.T
  let c := ebarColMove k v + GliderKind.Ebar.returns.d
  decide (0 ≤ t) && decide (-120 + t + 2 ≤ c - 1) && decide (c + 3 + t + 2 < 180) && triTopB ebarRows (-120) t.toNat c

theorem ebarMovedB_sound (k : Int) (v : Int × Int × Int) (h : ebarMovedB k v = true) : EbarMovedTri k v := by
  simp only [ebarMovedB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have ht := Int.toNat_of_nonneg h0
  exact ⟨_, ht, (ebar_tri _ _ (by rw [ht]; exact h1) (by rw [ht]; exact h2)).2 h3⟩

theorem ebarMoved_found : ebarLeftLit.all (ebarMovedB (1 - 4)) = true ∧ ebarRightLit.all (ebarMovedB 1) = true := by
  decide +kernel

theorem ebarLeftMoved_tri (v : Int × Int × Int) (hv : ebarLeftTop? = some v) : EbarMovedTri (1 - 4) v := by
  have := ebarMoved_found.1
  rw [ebarLeftLit_eq, hv] at this
  exact ebarMovedB_sound _ _ this

theorem ebarRightMoved_tri (v : Int × Int × Int) (hv : ebarRightTop? = some v) : EbarMovedTri 1 v := by
  have := ebarMoved_found.2
  rw [ebarRightLit_eq, hv] at this
  exact ebarMovedB_sound _ _ this

memo ebarRowLeft : Int := ebarRowLeftOf

memo ebarRowRight : Int := ebarRowRightOf

memo ebarColLeft : Int := ebarColLeftOf

memo ebarColRight : Int := ebarColRightOf

def hasTriTop (x : Row) (T : Nat) (c : Int) : Bool :=
  let B := rowBits x (-60) 150
  (List.range T).any fun t => triTopB B (-60) (t + 1) c

theorem hasTriTop_sound (x : Row) (T : Nat) (c : Int) (hT : T ≤ 8) (hc1 : -30 ≤ c) (hc2 : c < 30) :
    hasTriTop x T c = true ↔ ∃ t, t < T ∧ TriTop x (t + 1) c := by
  unfold hasTriTop
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨t, ht, h⟩; exact ⟨t, ht, (triTop_iff_bits x (-60) 150 (t + 1) c (by omega) (by omega)).2 h⟩
  · rintro ⟨t, ht, h⟩; exact ⟨t, ht, (triTop_iff_bits x (-60) 150 (t + 1) c (by omega) (by omega)).1 h⟩

def c2ColLeft? : Option Int :=
  ((List.range 30).map fun (j : Nat) => -1 - (j : Int)).find? (hasTriTop GliderKind.C2.config.row GliderKind.C2.returns.T)

def c2ColRight? : Option Int :=
  ((List.range 30).map fun (j : Nat) => (j : Int)).find? (hasTriTop GliderKind.C2.config.row GliderKind.C2.returns.T)

set_option maxRecDepth 100000 in
theorem c2Cols_found : c2ColLeft?.isSome ∧ c2ColRight?.isSome := by decide +kernel

def c2ColLeft : Int := c2ColLeft?.get c2Cols_found.1
def c2ColRight : Int := c2ColRight?.get c2Cols_found.2

theorem c2_reduce (t : Nat) (c : Int) (h : TriTop GliderKind.C2.config.row (t + 1) c) :
    ∃ s, s < GliderKind.C2.returns.T ∧ TriTop GliderKind.C2.config.row (s + 1) c := by
  have hT : GliderKind.C2.returns.T = 7 := rfl
  have hd : GliderKind.C2.returns.d = 0 := rfl
  obtain ⟨s, k, h1, h2, -, h'⟩ := triTop_reduce GliderKind.C2.returns (t + 1) c h
  rw [hd, Int.zero_mul, Int.sub_zero] at h'
  exact ⟨s - 1, by omega, by rwa [show s - 1 + 1 = s by omega]⟩

theorem c2Col_first (f : Nat → Int) (p : Int → Bool) (a : Int) (h : ((List.range 30).map f).find? p = some a) :
    p a = true ∧ ∃ i, i < 30 ∧ f i = a ∧ ∀ j, j < i → p (f j) = false := by
  rw [List.find?_map, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := List.find?_range_eq_some.mp hi
  exact ⟨h1, i, List.mem_range.mp h2, rfl, fun j hj => by simpa using h3 j hj⟩

theorem c2ColLeft_first : c2ColLeft? = some c2ColLeft := (Option.some_get c2Cols_found.1).symm

theorem c2ColRight_first : c2ColRight? = some c2ColRight := (Option.some_get c2Cols_found.2).symm

theorem c2ColLeft_nearest (c : Int) (hc : c2ColLeft < c) (hc' : c < 0) (t : Nat) :
    ¬ TriTop GliderKind.C2.config.row (t + 1) c := by
  intro h
  obtain ⟨-, i, hi, e, hf⟩ := c2Col_first _ _ _ c2ColLeft_first
  have hn := hf (-1 - c).toNat (by omega)
  rw [show -1 - (((-1 - c).toNat : Nat) : Int) = c by omega] at hn
  have := (hasTriTop_sound _ GliderKind.C2.returns.T c (by decide) (by omega) (by omega)).2 (c2_reduce t c h)
  rw [hn] at this
  cases this

theorem c2ColRight_nearest (c : Int) (hc : 0 ≤ c) (hc' : c < c2ColRight) (t : Nat) :
    ¬ TriTop GliderKind.C2.config.row (t + 1) c := by
  intro h
  obtain ⟨-, i, hi, e, hf⟩ := c2Col_first _ _ _ c2ColRight_first
  have hn := hf c.toNat (by omega)
  rw [show ((c.toNat : Nat) : Int) = c by omega] at hn
  have := (hasTriTop_sound _ GliderKind.C2.returns.T c (by decide) (by omega) (by omega)).2 (c2_reduce t c h)
  rw [hn] at this
  cases this

theorem c2ColLeft_hit : ∃ t, TriTop GliderKind.C2.config.row (t + 1) c2ColLeft := by
  obtain ⟨hp, i, hi, e, -⟩ := c2Col_first _ _ _ c2ColLeft_first
  obtain ⟨t, -, h⟩ := (hasTriTop_sound _ GliderKind.C2.returns.T _ (by decide) (by omega) (by omega)).1 hp
  exact ⟨t, h⟩

theorem c2ColRight_hit : ∃ t, TriTop GliderKind.C2.config.row (t + 1) c2ColRight := by
  obtain ⟨hp, i, hi, e, -⟩ := c2Col_first _ _ _ c2ColRight_first
  obtain ⟨t, -, h⟩ := (hasTriTop_sound _ GliderKind.C2.returns.T _ (by decide) (by omega) (by omega)).1 hp
  exact ⟨t, h⟩

end Rule110
