import Rule110.Ether.EbarChain

namespace Rule110

def Part.advance (q : Part) : Part :=
  if h : q.t + 1 < q.kind.returns.T then ⟨q.kind, q.t + 1, h, q.off⟩
  else ⟨q.kind, 0, q.kind.returns.pos, q.off + q.kind.returns.d⟩

def Part.advanceN : Nat → Part → Part
  | 0, q => q
  | n + 1, q => Part.advanceN n q.advance

theorem Part.advance_row (q : Part) :
    shiftRow (evolve q.advance.t (gliderRow q.kind.word.core q.kind.word.k q.kind.word.pl q.kind.word.pr))
        q.advance.off =
      evolve 1 (shiftRow (evolve q.t (gliderRow q.kind.word.core q.kind.word.k q.kind.word.pl q.kind.word.pr)) q.off) := by
  rw [evolve_shift, ← evolve_add]
  unfold Part.advance
  split
  · show shiftRow (evolve (q.t + 1) _) q.off = _; rw [Nat.add_comm]
  · rename_i h
    have hT : 1 + q.t = q.kind.returns.T := by have := q.ht; omega
    rw [hT]
    funext i
    simp only [shiftRow]
    have := q.kind.returns.sound (i - q.off)
    rw [GliderKind.config_row] at this
    rw [this]; simp only [evolve]; congr 1; omega

theorem Part.advanceN_row (n : Nat) (q : Part) :
    shiftRow (evolve (q.advanceN n).t (gliderRow q.kind.word.core q.kind.word.k q.kind.word.pl q.kind.word.pr))
        (q.advanceN n).off =
      evolve n (shiftRow (evolve q.t (gliderRow q.kind.word.core q.kind.word.k q.kind.word.pl q.kind.word.pr)) q.off) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have hk : q.advance.kind = q.kind := by unfold Part.advance; split <;> rfl
    have := ih q.advance
    rw [hk] at this
    show shiftRow (evolve (q.advance.advanceN n).t _) (q.advance.advanceN n).off = _
    rw [this, Part.advance_row, ← evolve_add]
def Part.lo (q : Part) : Int := q.entry.1 + q.off

def Part.hi (q : Part) : Int := q.lo + q.entry.2.2

def Part.asEbar (q : Part) : Option PlacedEbar :=
  if h : q.kind = .Ebar then some ⟨q.t, h ▸ q.ht, q.off⟩ else none

def clusterPeriod : Nat := GliderKind.Ebar.returns.T

def apartLoop : Nat → Part → Part → Bool
  | 0, _, _ => true
  | n + 1, p, q => decide (p.hi ≤ q.lo) && apartLoop n p.advance q.advance

theorem apartLoop_spec : ∀ (n : Nat) (p q : Part), apartLoop n p q = true →
    ∀ r, r < n → (p.advanceN r).hi ≤ (q.advanceN r).lo
  | 0, _, _, _, r, hr => absurd hr (Nat.not_lt_zero r)
  | n + 1, p, q, h, r, hr => by
    simp only [apartLoop, Bool.and_eq_true, decide_eq_true_eq] at h
    cases r with
    | zero => exact h.1
    | succ r => exact apartLoop_spec n p.advance q.advance h.2 r (by omega)

def apartOneCycle (p q : Part) : Bool := apartLoop clusterPeriod p q

theorem Part.advanceN_spec (n : Nat) (q : Part) :
    (q.advanceN n).kind = q.kind ∧ (q.advanceN n).t = (q.t + n) % q.kind.returns.T ∧
      (q.advanceN n).off = q.off + q.kind.returns.d * (((q.t + n) / q.kind.returns.T : Nat) : Int) := by
  induction n generalizing q with
  | zero =>
    refine ⟨rfl, (Nat.mod_eq_of_lt q.ht).symm, ?_⟩
    simp [Part.advanceN, Nat.div_eq_of_lt q.ht]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih q.advance
    show (q.advance.advanceN n).kind = _ ∧ (q.advance.advanceN n).t = _ ∧ (q.advance.advanceN n).off = _
    have hT := q.kind.returns.pos
    by_cases h : q.t + 1 < q.kind.returns.T
    · have e : q.advance = ⟨q.kind, q.t + 1, h, q.off⟩ := dite_eq_left_of_eq_true (eq_true h)
      rw [e] at h1 h2 h3 ⊢
      simp only at h1 h2 h3
      refine ⟨h1, by rw [h2]; congr 1; omega, by rw [h3, show q.t + 1 + n = q.t + (n + 1) by omega]⟩
    · have e : q.advance = ⟨q.kind, 0, q.kind.returns.pos, q.off + q.kind.returns.d⟩ := dite_eq_right_of_eq_false (eq_false h)
      rw [e] at h1 h2 h3 ⊢
      have ht : q.t + 1 = q.kind.returns.T := by have := q.ht; omega
      refine ⟨h1, ?_, ?_⟩
      · rw [h2, show q.t + (n + 1) = n + q.kind.returns.T by omega, Nat.add_mod_right]; simp
      · rw [h3, show q.t + (n + 1) = n + q.kind.returns.T by omega, Nat.add_div_right _ hT]
        simp only [Nat.zero_add]; push_cast; rw [Int.mul_add, Int.mul_one]; omega

theorem Part.advanceN_period (q : Part) (n m : Nat) :
    (q.advanceN (n + q.kind.returns.T * m)).lo = (q.advanceN n).lo + q.kind.returns.d * (m : Int) ∧
    (q.advanceN (n + q.kind.returns.T * m)).hi = (q.advanceN n).hi + q.kind.returns.d * (m : Int) := by
  obtain ⟨a1, a2, a3⟩ := Part.advanceN_spec (n + q.kind.returns.T * m) q
  obtain ⟨b1, b2, b3⟩ := Part.advanceN_spec n q
  have hT := q.kind.returns.pos
  have ht : q.t + (n + q.kind.returns.T * m) = (q.t + n) + q.kind.returns.T * m := by omega
  rw [ht, Nat.add_mul_mod_self_left] at a2
  rw [ht, Nat.add_mul_div_left _ _ hT] at a3
  have he : (q.advanceN (n + q.kind.returns.T * m)).entry = (q.advanceN n).entry := by
    unfold Part.entry
    generalize q.advanceN (n + q.kind.returns.T * m) = x at a1 a2 a3
    generalize q.advanceN n = y at b1 b2 b3
    obtain ⟨xk, xt, xh, xo⟩ := x; obtain ⟨yk, yt, yh, yo⟩ := y
    simp only at a1 a2 b1 b2; subst a1 b1; subst a2 b2; rfl
  simp only [Part.hi, Part.lo, he, a3, b3]; push_cast; rw [Int.mul_add]; omega

theorem partsApart_forever (p q : Part)
    (hp : clusterPeriod % p.kind.returns.T = 0) (hq : clusterPeriod % q.kind.returns.T = 0)
    (hd : p.kind.returns.d * ((clusterPeriod / p.kind.returns.T : Nat) : Int) =
      q.kind.returns.d * ((clusterPeriod / q.kind.returns.T : Nat) : Int))
    (h : apartOneCycle p q = true) (n : Nat) :
    (p.advanceN n).hi ≤ (q.advanceN n).lo := by
  have hc : 0 < clusterPeriod := GliderKind.Ebar.returns.pos
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hn : n < clusterPeriod
    · exact apartLoop_spec _ p q h n hn
    · have e1 : n = (n - clusterPeriod) + p.kind.returns.T * (clusterPeriod / p.kind.returns.T) := by
        have := Nat.div_add_mod clusterPeriod p.kind.returns.T; omega
      have e2 : n = (n - clusterPeriod) + q.kind.returns.T * (clusterPeriod / q.kind.returns.T) := by
        have := Nat.div_add_mod clusterPeriod q.kind.returns.T; omega
      have i := ih (n - clusterPeriod) (by omega)
      have a := (Part.advanceN_period p (n - clusterPeriod) (clusterPeriod / p.kind.returns.T)).2
      have b := (Part.advanceN_period q (n - clusterPeriod) (clusterPeriod / q.kind.returns.T)).1
      rw [← e1] at a; rw [← e2] at b
      rw [a, b]
      omega

def clusterTime (k : GliderKind) (t x : Int) (_hk : clusterPeriod % k.returns.T = 0) : Part :=
  let T : Int := clusterPeriod
  let r := (t % T).toNat
  ⟨k, r % k.returns.T, Nat.mod_lt _ k.returns.pos,
   x + GliderKind.Ebar.returns.d * (t / T) + k.returns.d * ((r / k.returns.T : Nat) : Int)⟩

def ClusterKind (k : GliderKind) : Prop :=
  clusterPeriod % k.returns.T = 0 ∧
    k.returns.d * ((clusterPeriod / k.returns.T : Nat) : Int) = GliderKind.Ebar.returns.d

instance (k : GliderKind) : Decidable (ClusterKind k) := inferInstanceAs (Decidable (_ ∧ _))

theorem clusterKind_Ebar : ClusterKind .Ebar := by
  have h := GliderKind.Ebar.returns.pos
  refine ⟨Nat.mod_self _, ?_⟩
  simp [clusterPeriod, Nat.div_self h]

def Part.shift (x : Int) (q : Part) : Part := { q with off := q.off + x }

end Rule110
