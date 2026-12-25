import Lean
import Rule110.Run.Meeting
import Rule110.Ether.Class
import Rule110.Fast.CollisionRun

namespace Rule110

open Lean Elab Command Term Meta

syntax "found " ident " : " term " := " term : command

elab_rules : command
  | `(found $id : $ty := $val) => liftTermElabM do
    let type ← instantiateMVars (← elabType ty)
    let e ← elabTerm (← `((Lean.toExpr ($val : $ty) : Lean.Expr))) (some (mkConst ``Expr))
    synthesizeSyntheticMVarsNoPostponing
    let v ← unsafe evalExpr Expr (mkConst ``Expr) (← instantiateMVars e)
    let fullName := (← getCurrNamespace) ++ id.getId
    let val : DefinitionVal := DefinitionVal.mk (ConstantVal.mk fullName [] type) v (ReducibilityHints.regular 1)
      DefinitionSafety.safe [fullName]
    addAndCompile (Declaration.defnDecl val)

deriving instance Lean.ToExpr for GliderKind

namespace Check

open Free

abbrev Code := GliderKind × Nat × Int

def glider (c : Code) : PlacedGlider :=
  ⟨c.1, c.2.1 % c.1.returns.T, Nat.mod_lt _ c.1.returns.pos, c.2.2⟩

def code (g : PlacedGlider) : Code := (g.kind, g.t, g.d)

structure Data where
  T : Nat
  edges : List (Int × Int)
  out : List Code

def margin : Nat := 30

def lowOf (ps : List Piece) : Int := ps.foldl (fun m p => min m p.1) (ps.head?.map (·.1) |>.getD 0)

def highOf (ps : List Piece) : Int :=
  ps.foldl (fun m p => max m (p.1 + p.2.2.1)) (ps.head?.map (fun p => p.1 + (p.2.2.1 : Int)) |>.getD 0)

structure Frame where
  P : Int
  Q : Int
  L : Int
  R : Int
  a : Int
  N : Nat
  E : Nat

def frame (inp : List PlacedGlider) (T : Nat) : Frame :=
  let ps := inp.map Crossing.piece
  let L := lowOf ps
  let R := highOf ps
  let a := L - 2 * T - margin
  let N := (R - L).toNat + 4 * T + 2 * margin
  ⟨leftEther inp, lastPhase (leftEther inp) ps, L, R, a, N, etherBits 0 (N + 14)⟩

def ether (f : Frame) (ph : Int) : Nat := (f.E >>> (ph % 14).toNat) % 2 ^ f.N

def start (inp : List PlacedGlider) (f : Frame) : Nat := placeBits f.P (inp.map Crossing.piece) f.a f.N

def matchF (N w : Nat) : Nat :=
  spatialF.zipIdx.foldl (fun m p => m &&& (if p.1 then w >>> p.2 else (w >>> p.2) ^^^ (2 ^ N - 1))) (2 ^ N - 1)

def stepOk (f : Frame) (t : Nat) (w : Nat) (e : Int × Int) : Bool :=
  decide (e.1 ≤ f.a + f.N - t ∧ f.a + t ≤ e.2) && bitsAgree w (ether f (f.a + f.P + 4 * t)) t (e.1 - f.a).toNat &&
    bitsAgree w (ether f (f.a + f.Q + 4 * t)) (e.2 - f.a).toNat (f.N - t) &&
    bitsAgree (matchF f.N w) 0 t (f.N - t - 13)

def loop (f : Frame) : Nat → Nat → List (Int × Int) → Bool
  | _, _, [] => true
  | t, w, e :: es => stepOk f t w e && loop f (t + 1) (bitStep f.N w) es

theorem loop_spec (f : Frame) : ∀ (es : List (Int × Int)) (t w : Nat), loop f t w es = true →
    ∀ k e, es[k]? = some e → stepOk f (t + k) (bitRun f.N k w) e = true
  | [], _, _, _, k, e, h => by simp at h
  | x :: es, t, w, h, k, e, hk => by
    simp only [loop, Bool.and_eq_true] at h
    cases k with
    | zero =>
      have : x = e := Option.some.inj hk
      subst this; exact h.1
    | succ k =>
      have := loop_spec f es (t + 1) (bitStep f.N w) h.2 k e (by simpa using hk)
      rw [bitRun_succ'] at this
      rwa [show t + (k + 1) = t + 1 + k by omega]

def slowB : List (Int × Int) → Bool
  | x :: y :: rest =>
    decide (x.1 - 1 ≤ y.1 ∧ y.1 ≤ x.1 + 1 ∧ x.2 - 1 ≤ y.2 ∧ y.2 ≤ x.2 + 1) && slowB (y :: rest)
  | _ => true

theorem slow_spec : ∀ (es : List (Int × Int)), slowB es = true → ∀ k x y, es[k]? = some x → es[k + 1]? = some y →
    x.1 - 1 ≤ y.1 ∧ y.1 ≤ x.1 + 1 ∧ x.2 - 1 ≤ y.2 ∧ y.2 ≤ x.2 + 1
  | [], _, k, x, y, h, _ => by simp at h
  | [_], _, k, x, y, _, h => by simp at h
  | a :: b :: rest, s, k, x, y, h1, h2 => by
    simp only [slowB, Bool.and_eq_true, decide_eq_true_eq] at s
    cases k with
    | zero =>
      have e1 : a = x := Option.some.inj h1
      have e2 : b = y := Option.some.inj h2
      subst e1 e2; exact s.1
    | succ k => exact slow_spec (b :: rest) s.2 k x y (by simpa using h1) (by simpa using h2)

def joinedB : List PlacedGlider → Bool
  | a :: b :: rest => ((a.rightPhase - b.leftPhase) % 14 == 0) && joinedB (b :: rest)
  | _ => true

theorem joined_spec : ∀ l, joinedB l = true → Joined l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    simp only [joinedB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, joined_spec (b :: rest) h.2⟩

def apartB : List PlacedGlider → Bool
  | a :: b :: rest => decide (a.hi ≤ b.lo) && apartB (b :: rest)
  | _ => true

theorem apart_spec : ∀ l, apartB l = true → Apart 0 l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    simp only [apartB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by omega, apart_spec (b :: rest) h.2⟩

def gapsB (R : Int) : Nat → PlacedGlider → PlacedGlider → Bool
  | 0, _, _ => true
  | n + 1, a, b => decide (a.hi + R ≤ b.lo) && gapsB R n a.advance b.advance

theorem gaps_spec (R : Int) : ∀ (n : Nat) (a b : PlacedGlider), gapsB R n a b = true →
    ∀ r, r < n → R ≤ gap a b r
  | 0, _, _, _, r, hr => absurd hr (Nat.not_lt_zero r)
  | n + 1, a, b, h, r, hr => by
    simp only [gapsB, Bool.and_eq_true, decide_eq_true_eq] at h
    cases r with
    | zero => show R ≤ b.lo - a.hi; omega
    | succ r => exact gaps_spec R n a.advance b.advance h.2 r (by omega)

def wideningB : List PlacedGlider → Bool
  | a :: b :: rest => decide (0 ≤ widening a b) && gapsB 4 (period a b) a b && wideningB (b :: rest)
  | _ => true

theorem widening_spec : ∀ l, wideningB l = true → Widening 4 l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    simp only [wideningB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨⟨h.1.1, gaps_spec 4 _ a b h.1.2⟩, widening_spec (b :: rest) h.2⟩

theorem apart_mono {c d : Int} (h : d ≤ c) : ∀ l : List PlacedGlider, Apart c l → Apart d l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, x => ⟨by have := x.1; omega, apart_mono h (b :: rest) x.2⟩

theorem out_wide (out : List PlacedGlider) (hj : joinedB out = true) (hw : wideningB out = true) :
    Flies out ∧ ∀ n, Apart 0 (out.map (advanceN n)) := by
  have w := widening_spec out hw
  refine ⟨?_, fun n => apart_mono (by omega) _ (apart_widening 4 n out w)⟩
  cases out with
  | nil => trivial
  | cons a rest => exact fun n => flight_widening n a rest (joined_spec _ hj) w

theorem advanceN_then (k m : Nat) (g : PlacedGlider) : advanceN m (advanceN k g) = advanceN (k + m) g := by
  induction k generalizing g with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [Nat.add_right_comm]; exact ih g.advance

def flyB (a b : PlacedGlider) (k : Nat) : Bool :=
  joinedB [a, b] && meetsB k a b && wideningB [advanceN k a, advanceN k b]

theorem fly_spec (a b : PlacedGlider) (k : Nat) (h : flyB a b k = true) :
    Flies [a, b] ∧ ∀ n, Apart 0 ([a, b].map (advanceN n)) := by
  unfold flyB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hj, hm⟩, hw⟩ := h
  have j := joined_spec _ hj
  have w := widening_spec _ hw
  have early : ∀ n, n ≤ k → evolve n (Crossing.row a.leftPhase [a, b]) =
      Crossing.row (advanceN n a).leftPhase [advanceN n a, advanceN n b] := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have one := (meet_steps _ _ (joined_advance n _ j).1 (meets_spec k a b hm n (by omega))).1.2.2
      rw [advanceN_succ, advanceN_succ, Nat.add_comm n 1, evolve_add 1 n, ih (by omega)]
      exact one
  have late : ∀ m, k + m = m + k := fun m => Nat.add_comm k m
  refine ⟨fun n => ?_, fun n => ?_⟩
  · by_cases hn : n ≤ k
    · exact early n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    have x := flight_widening m (advanceN k a) [advanceN k b] (joined_advance k _ j) w
    simp only [List.map_cons, List.map_nil, advanceN_then] at x
    rw [late m, evolve_add m k, early k (Nat.le_refl _), ← late m]
    exact x
  · by_cases hn : n < k
    · have z := meets_spec k a b hm n hn
      unfold meetB at z
      simp only [Bool.and_eq_true, decide_eq_true_eq] at z
      exact ⟨by have := z.1.1; omega, trivial⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    have x := apart_widening 4 m _ w
    simp only [List.map_cons, List.map_nil, advanceN_then] at x
    exact apart_mono (by omega) _ x

def flyTime (a b : PlacedGlider) (H : Nat) : Option Nat := (List.range H).find? fun k => flyB a b k

def endOk (inp out : List PlacedGlider) (f : Frame) (T : Nat) : Bool :=
  let ps := out.map Crossing.piece
  let P := leftEther out
  decide ((P - (f.P + 4 * T)) % 14 = 0 ∧ (lastPhase P ps - (f.Q + 4 * T)) % 14 = 0) &&
    ps.all (fun p => decide (f.a + T ≤ p.1)) && ps.all (fun p => decide (p.1 + p.2.2.1 ≤ f.a + f.N - T)) &&
    bitsAgree (bitRun f.N T (start inp f)) (placeBits P ps f.a f.N) T (f.N - T)

def endsB (out : List PlacedGlider) (d : Data) : Bool :=
  d.edges.all (fun e => decide (e.1 ≤ e.2)) &&
    (match out.head? with | some g => decide ((d.edges[d.T]?.getD (0, 0)).1 ≤ g.lo) | none => false) &&
    (match out.getLast? with | some g => decide (g.hi ≤ (d.edges[d.T]?.getD (0, 0)).2) | none => false)

def meetingB (inp : List PlacedGlider) (d : Data) : Bool :=
  let f := frame inp d.T
  let out := d.out.map glider
  !inp.isEmpty && !out.isEmpty && joinedB inp && apartB inp && joinedB out &&
    (inp.map Crossing.piece).all (fun p => decide (f.L ≤ p.1)) &&
    (inp.map Crossing.piece).all (fun p => decide (p.1 + p.2.2.1 ≤ f.R)) && decide (f.L ≤ f.R) &&
    (d.edges.length == d.T + 1) && slowB d.edges && loop f 0 (start inp f) d.edges && endOk inp out f d.T && endsB out d

def edgeL (d : Data) (t : Nat) : Int := (d.edges[t]?.getD (0, 0)).1

def edgeR (d : Data) (t : Nat) : Int := (d.edges[t]?.getD (0, 0)).2

theorem rowOf_eq (gs : List PlacedGlider) (h : gs ≠ []) : rowOf gs = placeRow (leftEther gs) (gs.map Crossing.piece) := by
  cases gs with
  | nil => exact absurd rfl h
  | cons a l => rfl

theorem rightEther_eq : ∀ (gs : List PlacedGlider) (P : Int), gs ≠ [] →
    lastPhase P (gs.map Crossing.piece) = rightEther gs
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | a :: b :: l, P, _ => by
    show lastPhase a.rightPhase ((b :: l).map Crossing.piece) = rightEther (b :: l)
    exact rightEther_eq (b :: l) _ (List.cons_ne_nil _ _)

theorem ether_testBit (f : Frame) (hE : f.E = etherBits 0 (f.N + 14)) (ph : Int) (k : Nat) (hk : k < f.N) :
    (ether f ph).testBit k = etherRow (ph + k) := by
  unfold ether
  have h14 : (ph % 14).toNat < 14 := by omega
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hE, etherBits_testBit]
  simp only [hk, decide_true, Bool.true_and, show (ph % 14).toNat + k < f.N + 14 by omega]
  exact etherRow_congr (by omega)

theorem matchF_testBit (N w k : Nat) (hk : k < N)
    (h : ∀ p ∈ spatialF.zipIdx, w.testBit (k + p.2) = p.1) : (matchF N w).testBit k = true := by
  unfold matchF
  have ones : (2 ^ N - 1).testBit k = true := by rw [Nat.testBit_two_pow_sub_one]; simp [hk]
  have key : ∀ (l : List (Bool × Nat)) (m : Nat), (∀ p ∈ l, w.testBit (k + p.2) = p.1) → m.testBit k = true →
      (l.foldl (fun m p => m &&& (if p.1 then w >>> p.2 else (w >>> p.2) ^^^ (2 ^ N - 1))) m).testBit k = true := by
    intro l
    induction l with
    | nil => intro m _ hm; exact hm
    | cons p l ih =>
      intro m hp hm
      refine ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)) ?_
      have x := hp p List.mem_cons_self
      rw [Nat.testBit_and, hm, Bool.true_and]
      cases hb : p.1
      · rw [hb] at x
        rw [ite_eq_right (by simp), Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm, x, ones]; rfl
      · rw [hb] at x
        rw [ite_eq_left rfl, Nat.testBit_shiftRight, Nat.add_comm, x]
  exact key _ _ h ones

theorem ether_quiet : ∀ r : Fin 14, spatial etherRow (r.val : Int) 14 ≠ spatialF := by
  decide +kernel

theorem ether_quiet_at (x : Row) (j : Int) (q : Int) (h : ∀ k : Nat, k < 14 → x (j + k) = etherRow (j + k + q)) :
    spatial x j spatialF.length ≠ spatialF := by
  have len : spatialF.length = 14 := by decide
  rw [len]
  have e : spatial x j 14 = spatial etherRow (((j + q) % 14).toNat : Int) 14 := by
    unfold spatial
    apply List.map_congr_left
    intro k hk
    have hk' := List.mem_range.mp hk
    show x (j + (k : Int)) = etherRow ((((j + q) % 14).toNat : Int) + (k : Int))
    rw [h k hk']
    exact etherRow_congr (by omega)
  rw [e]
  exact ether_quiet ⟨((j + q) % 14).toNat, by omega⟩

theorem meeting_sound (inp : List PlacedGlider) (d : Data) (h : meetingB inp d = true)
    (hf : Flies (d.out.map glider)) (ho : ∀ n, Apart 0 ((d.out.map glider).map (advanceN n))) :
    Meeting d.T (edgeL d) (edgeR d) inp (d.out.map glider) := by
  unfold meetingB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ni, no⟩, ji⟩, ai⟩, jo⟩, hL⟩, hR⟩, hLR⟩, len⟩, slow⟩, run⟩, fin⟩, ends⟩ := h
  generalize d.out.map glider = out at no jo fin ends hf ho ⊢
  have ni' : inp ≠ [] := by intro e; rw [e] at ni; simp at ni
  have no' : out ≠ [] := by intro e; rw [e] at no; simp at no
  generalize hf0 : frame inp d.T = f at hL hR hLR run fin
  have fP : f.P = leftEther inp := by rw [← hf0]; rfl
  have fQ : f.Q = rightEther inp := by rw [← hf0]; exact rightEther_eq inp _ ni'
  have fE : f.E = etherBits 0 (f.N + 14) := by rw [← hf0]; rfl
  have fa : f.a = f.L - 2 * d.T - margin := by rw [← hf0]; rfl
  have fN : f.N = (f.R - f.L).toNat + 4 * d.T + 2 * margin := by rw [← hf0]; rfl
  have m30 : margin = 30 := rfl
  have row0 : rowOf inp = placeRow f.P (inp.map Crossing.piece) := by rw [fP]; exact rowOf_eq inp ni'
  have w0 : start inp f = bitsOf (rowOf inp) f.a f.N := by rw [row0, bitsOf_placeRow]; rfl
  have left : ∀ (t : Nat) (i : Int), i < f.L - t → evolve t (rowOf inp) i = etherRow (i + f.P + 4 * t) := by
    intro t i hi
    have h0 : ∀ j, j < f.L → rowOf inp j = etherAt f.P j := by
      intro j hj; rw [row0, placeRow_left _ _ f.L j hL hj]; rfl
    rw [evolve_agree_left h0 t i hi, evolve_etherAt]
  have right : ∀ (t : Nat) (i : Int), f.R + t ≤ i → evolve t (rowOf inp) i = etherRow (i + f.Q + 4 * t) := by
    intro t i hi
    have h0 : ∀ j, f.R ≤ j → rowOf inp j = etherAt f.Q j := by
      intro j hj
      rw [row0, placeRow_right _ _ f.R j hR hj, rightEther_eq inp _ ni', fQ]; rfl
    rw [evolve_agree_right h0 t i hi, evolve_etherAt]
  have cells : ∀ t k : Nat, t ≤ k → k < f.N - t →
      (bitRun f.N t (start inp f)).testBit k = evolve t (rowOf inp) (f.a + k) := by
    intro t k h1 h2
    have := bitRun_sound (Nat.le_refl _) (holds_bitsOf (rowOf inp) f.a f.N) t k (by omega) h2
    rw [w0]; exact this.symm
  have ok : ∀ t, t ≤ d.T → stepOk f t (bitRun f.N t (start inp f)) (edgeL d t, edgeR d t) = true := by
    intro t ht
    have hl : t < d.edges.length := by omega
    have := loop_spec f d.edges 0 (start inp f) run t _ (List.getElem?_eq_getElem hl)
    rw [Nat.zero_add] at this
    have e : (edgeL d t, edgeR d t) = d.edges[t] := by
      unfold edgeL edgeR; rw [List.getElem?_eq_getElem hl]; rfl
    rwa [e]
  refine
    { inJoined := joined_spec _ ji, inOrder := apart_spec _ ai, outJoined := joined_spec _ jo, outFlies := hf,
      outOrder := ho, run := ?_, leftSlow := ?_, rightSlow := ?_, outside := ?_, quiet := ?_,
      inNonempty := ni', outNonempty := no', edgesOrdered := ?_, edgeFirst := ?_, edgeLast := ?_ }
  · unfold endOk at fin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fin
    obtain ⟨⟨⟨⟨p1, p2⟩, oL⟩, oR⟩, cmp⟩ := fin
    have rowo : rowOf out = placeRow (leftEther out) (out.map Crossing.piece) := rowOf_eq out no'
    funext i
    by_cases h1 : i < f.a + d.T
    · rw [left d.T i (by omega), rowo, placeRow_left _ _ _ i oL h1]
      exact etherRow_congr (by omega)
    by_cases h2 : f.a + f.N - d.T ≤ i
    · rw [right d.T i (by omega), rowo, placeRow_right _ _ _ i oR h2]
      exact etherRow_congr (by omega)
    have c := cells d.T (i - f.a).toNat (by omega) (by omega)
    have c' := bitsAgree_testBit cmp (i - f.a).toNat (by omega) (by omega)
    rw [c, placeBits_testBit, show f.a + ((i - f.a).toNat : Int) = i by omega] at c'
    rw [c', rowo]
    simp only [show (i - f.a).toNat < f.N by omega, decide_true, Bool.true_and]
  · intro t ht
    have a1 : t < d.edges.length := by omega
    have a2 : t + 1 < d.edges.length := by omega
    have := slow_spec _ slow t _ _ (List.getElem?_eq_getElem a1) (List.getElem?_eq_getElem a2)
    unfold edgeL
    rw [List.getElem?_eq_getElem a1, List.getElem?_eq_getElem a2]
    exact ⟨this.1, this.2.1⟩
  · intro t ht
    have a1 : t < d.edges.length := by omega
    have a2 : t + 1 < d.edges.length := by omega
    have := slow_spec _ slow t _ _ (List.getElem?_eq_getElem a1) (List.getElem?_eq_getElem a2)
    unfold edgeR
    rw [List.getElem?_eq_getElem a1, List.getElem?_eq_getElem a2]
    exact ⟨this.2.2.1, this.2.2.2⟩
  · intro t ht i
    have s := ok t ht
    unfold stepOk at s
    simp only [Bool.and_eq_true] at s
    obtain ⟨⟨⟨sb, sl0⟩, sr0⟩, -⟩ := s
    have sb' : edgeL d t ≤ f.a + f.N - t ∧ f.a + t ≤ edgeR d t := of_decide_eq_true sb
    have sl : bitsAgree (bitRun f.N t (start inp f)) (ether f (f.a + f.P + 4 * t)) t (edgeL d t - f.a).toNat = true := sl0
    have sr : bitsAgree (bitRun f.N t (start inp f)) (ether f (f.a + f.Q + 4 * t)) (edgeR d t - f.a).toNat
        (f.N - t) = true := sr0
    rw [← fP, ← fQ]
    constructor
    · intro hi
      by_cases c : i < f.L - t
      · exact left t i c
      by_cases c2 : f.R + t ≤ i
      · have y := right t i c2
        have x := bitsAgree_testBit sl (i - f.a).toNat (by omega) (by omega)
        rw [cells t _ (by omega) (by omega), ether_testBit f fE _ _ (by omega),
          show f.a + ((i - f.a).toNat : Int) = i by omega] at x
        rw [x]
        exact etherRow_congr (by omega)
      have x := bitsAgree_testBit sl (i - f.a).toNat (by omega) (by omega)
      rw [cells t _ (by omega) (by omega), ether_testBit f fE _ _ (by omega),
        show f.a + ((i - f.a).toNat : Int) = i by omega] at x
      rw [x]
      exact etherRow_congr (by omega)
    · intro hi
      by_cases c : f.R + t ≤ i
      · exact right t i c
      have x := bitsAgree_testBit sr (i - f.a).toNat (by omega) (by omega)
      rw [cells t _ (by omega) (by omega), ether_testBit f fE _ _ (by omega),
        show f.a + ((i - f.a).toNat : Int) = i by omega] at x
      rw [x]
      exact etherRow_congr (by omega)
  · intro t ht j
    have s := ok t ht
    unfold stepOk at s
    simp only [Bool.and_eq_true] at s
    obtain ⟨-, sq⟩ := s

    by_cases c : j + 13 < f.L - t
    · exact ether_quiet_at _ j (f.P + 4 * t) (fun k hk => by rw [left t _ (by omega)]; congr 1; omega)
    by_cases c2 : f.R + t ≤ j
    · exact ether_quiet_at _ j (f.Q + 4 * t) (fun k hk => by rw [right t _ (by omega)]; congr 1; omega)
    intro hs
    have len14 : spatialF.length = 14 := by decide
    have q := bitsAgree_testBit sq
    have bad : (matchF f.N (bitRun f.N t (start inp f))).testBit (j - f.a).toNat = true := by
      apply matchF_testBit _ _ _ (by omega)
      intro p hp
      obtain ⟨-, lt, ep⟩ := List.mem_zipIdx hp
      simp only [Nat.zero_add, Nat.sub_zero] at lt ep
      rw [cells t _ (by omega) (by omega),
        show f.a + (((j - f.a).toNat + p.2 : Nat) : Int) = j + (p.2 : Int) by omega, ep]
      have := congrArg (fun l => l[p.2]?) hs
      simp only [spatial, List.getElem?_map, List.getElem?_range lt] at this
      rw [List.getElem?_eq_getElem lt] at this
      exact Option.some.inj this
    have z := q (j - f.a).toNat (by omega) (by omega)
    rw [bad, Nat.zero_testBit] at z
    exact Bool.noConfusion z
  · intro t ht
    have hl : t < d.edges.length := by omega
    unfold endsB at ends
    simp only [Bool.and_eq_true] at ends
    have z := of_decide_eq_true (List.all_eq_true.mp ends.1.1 _ (List.getElem_mem hl))
    unfold edgeL edgeR
    rw [List.getElem?_eq_getElem hl]
    exact z
  · intro g hg
    unfold endsB at ends
    simp only [Bool.and_eq_true] at ends
    have z := ends.1.2
    rw [hg] at z
    exact of_decide_eq_true z
  · intro g hg
    unfold endsB at ends
    simp only [Bool.and_eq_true] at ends
    have z := ends.2
    rw [hg] at z
    exact of_decide_eq_true z

deriving instance Lean.ToExpr for Data

def rawEdges (_inp : List PlacedGlider) (f : Frame) (t w : Nat) : Int × Int :=
  let n := f.N - 2 * t
  let dl := ((w ^^^ ether f (f.a + f.P + 4 * t)) >>> t) % 2 ^ n
  let dr := ((w ^^^ ether f (f.a + f.Q + 4 * t)) >>> t) % 2 ^ n
  (f.a + t + lowestBit dl, f.a + t + Nat.log2 dr + 1)

def slower : List (Int × Int) → List (Int × Int)
  | [] => []
  | x :: xs =>
    match slower xs with
    | [] => [x]
    | y :: ys => (min x.1 (y.1 + 1), max x.2 (y.2 - 1)) :: y :: ys

def envelope (es : List (Int × Int)) : List (Int × Int) :=
  let fwd := es.foldl (fun (acc : List (Int × Int)) x =>
    match acc with
    | [] => [x]
    | y :: _ => (min x.1 (y.1 + 1), max x.2 (y.2 - 1)) :: acc) []
  slower fwd.reverse

def searchFrom (inp : List PlacedGlider) (f : Frame) (stop : List PlacedGlider → Bool) :
    Nat → Nat → Nat → List (Int × Int) → Data
  | 0, _, _, _ => ⟨0, [], []⟩
  | k + 1, t, w, es =>
    let es := rawEdges inp f t w :: es
    let n := f.N - 2 * t
    let got : Option (List PlacedGlider) :=
      if t = 0 then none else
        (readFrom ((w >>> t) % 2 ^ n) n (f.a + t) n 0 (f.P + 4 * t)).bind (placeAll (f.P + 4 * t))
    match got with
    | some gs => if stop gs then ⟨t, envelope es.reverse, gs.map code⟩
        else searchFrom inp f stop k (t + 1) (bitStep f.N w) es
    | none => searchFrom inp f stop k (t + 1) (bitStep f.N w) es

def search (inp : List PlacedGlider) (H : Nat) (stop : List PlacedGlider → Bool) : Data :=
  let f := frame inp H
  searchFrom inp f stop H 0 (start inp f) []

def done (k : List GliderKind) (gs : List PlacedGlider) : Bool :=
  (gs.map (·.kind) == k) && joinedB gs && wideningB gs

def soon (k : List GliderKind) (gs : List PlacedGlider) : Bool :=
  (gs.map (·.kind) == k) &&
    match gs with
    | [a, b] => (flyTime a b 420).isSome
    | _ => false

def overB (a b : PlacedGlider) (r : Int) : Bool :=
  match overBetween a b with
  | some o => o % 4 == r
  | none => false

theorem over_of (a b : PlacedGlider) (r : Int) (h : overB a b r = true) : Over a b r := by
  unfold overB at h
  split at h
  · rename_i o e
    exact ⟨o, e, by simpa using h⟩
  · exact Bool.noConfusion h

def overAtB (a b : PlacedGlider) (right : Bool) (r : Int) : Bool :=
  match a.col right, b.col right with
  | some x, some y => decide ((y - x) % 2 = 0 ∧ overOf (y - x) % 4 = r)
  | _, _ => false

theorem overAt_of (a b : PlacedGlider) (right : Bool) (r : Int) (h : overAtB a b right r = true) :
    OverAt a b right r := by
  unfold overAtB at h
  split at h
  · rename_i x y e1 e2
    exact ⟨x, y, e1, e2, of_decide_eq_true h⟩
  · exact Bool.noConfusion h

def upB (a b : PlacedGlider) (r : Int) : Bool :=
  match upBetween 0 a b with
  | some u => u % 6 == r
  | none => false

theorem up_of (a b : PlacedGlider) (r : Int) (h : upB a b r = true) : Up a b r := by
  unfold upB at h
  split at h
  · rename_i u e
    exact ⟨u, e, by simpa using h⟩
  · exact Bool.noConfusion h

def upAtB (a : PlacedGlider) (s : Int) (ra : Bool) (b : PlacedGlider) (t : Int) (rb : Bool) (off r : Int) : Bool :=
  match a.upKey s ra, b.upKey t rb with
  | some x, some y => decide ((y - x + off) % 14 = 0 ∧ (y - x + off) / 14 % 6 = r)
  | _, _ => false

theorem upAt_of (a : PlacedGlider) (s : Int) (ra : Bool) (b : PlacedGlider) (t : Int) (rb : Bool) (off r : Int)
    (h : upAtB a s ra b t rb off r = true) : UpAt a s ra b t rb off r := by
  unfold upAtB at h
  split at h
  · rename_i x y e1 e2
    exact ⟨x, y, e1, e2, of_decide_eq_true h⟩
  · exact Bool.noConfusion h

theorem flies_single (g : PlacedGlider) : Flies [g] :=
  fun n => flight_widening n g [] trivial trivial

theorem clear_single (a b : PlacedGlider) (h : gapsB 4 (period a b + 1) a b = true) : Clear [a] [b] :=
  ⟨flies_single a, flies_single b, a, b, rfl, rfl, fun m hm => gaps_spec 4 _ a b h m (by omega)⟩

def reachC2 : Int :=
  (List.range 7).foldl (fun m t =>
    let e := (glider (.C2, t, 0)).entry
    max m (e.1 + e.2.2)) 0

theorem c2_entry : ∀ t : Fin GliderKind.C2.returns.T,
    (glider (.C2, t.val, 0)).entry.1 + ((glider (.C2, t.val, 0)).entry.2.2 : Int) ≤ reachC2 := by
  decide +kernel

theorem c2_still : GliderKind.C2.returns.d = 0 := by decide +kernel

theorem c2_hi (g : PlacedGlider) (h : g.kind = .C2) (n : Nat) : (advanceN n g).hi ≤ g.d + reachC2 := by
  obtain ⟨a1, -, a3⟩ := advanceN_spec n g
  have k : (advanceN n g).kind = .C2 := a1.trans h
  have d : (advanceN n g).d = g.d := by rw [a3, h, c2_still]; omega
  have key : ∀ p : PlacedGlider, p.kind = .C2 → p.hi ≤ p.d + reachC2 := by
    intro p hp
    obtain ⟨kk, t, ht, pd⟩ := p
    simp only at hp
    subst hp
    have x := c2_entry ⟨t, ht⟩
    have e : (glider (.C2, t, 0)).entry = (PlacedGlider.mk .C2 t ht pd).entry := by
      unfold PlacedGlider.entry glider
      simp only [Nat.mod_eq_of_lt ht]
    rw [e] at x
    show pd + (PlacedGlider.mk .C2 t ht pd).entry.1 + ((PlacedGlider.mk .C2 t ht pd).entry.2.2 : Int) ≤ pd + reachC2
    omega
  have := key _ k
  omega

def leftClearB (c : PlacedGlider) (d : Data) : Bool :=
  match sideCols .C2, sideCols c.kind with
  | some x, some y => d.edges.all fun e => decide (c.d + y.1 - x.2 - 20 + reachC2 + 16 ≤ e.1)
  | _, _ => false

theorem left_clear (c : PlacedGlider) (d : Data) (h : leftClearB c d = true) (len : d.edges.length = d.T + 1)
    (g : PlacedGlider) (hg : g.kind = .C2) (ap : C2Apart g c) : LeftClear (edgeL d) d.T g := by
  unfold leftClearB at h
  split at h
  · rename_i x y ex ey
    obtain ⟨-, o, ho, o10, -⟩ := ap
    have r := Meeting.over_read g c x y o (by rw [hg]; exact ex) ey ho
    intro t ht
    have hl : t < d.edges.length := by omega
    have z := of_decide_eq_true (List.all_eq_true.mp h _ (List.getElem_mem hl))
    have e : edgeL d t = (d.edges[t]).1 := by unfold edgeL; rw [List.getElem?_eq_getElem hl]; rfl
    have := c2_hi g hg t
    have C : clearance = 16 := rfl
    omega
  · exact Bool.noConfusion h

def envGo (w : Int) (b e : PlacedGlider) : PlacedGlider → PlacedGlider → List (Int × Int) → Bool
  | _, _, [] => true
  | a, c, x :: xs =>
    decide (x.2 ≤ max a.hi b.hi + w ∧ min c.lo e.lo - w ≤ x.1) && envGo w b e a.advance c.advance xs

theorem envGo_spec (w : Int) (b e : PlacedGlider) : ∀ (es : List (Int × Int)) (a c : PlacedGlider),
    envGo w b e a c es = true → ∀ t x, es[t]? = some x →
      x.2 ≤ max (advanceN t a).hi b.hi + w ∧ min (advanceN t c).lo e.lo - w ≤ x.1
  | [], _, _, _, t, x, h => by simp at h
  | y :: es, a, c, h, t, x, hx => by
    simp only [envGo, Bool.and_eq_true, decide_eq_true_eq] at h
    cases t with
    | zero =>
      have : y = x := Option.some.inj hx
      subst this; exact h.1
    | succ t => exact envGo_spec w b e es a.advance c.advance h.2 t x (by simpa using hx)

def envB (w : Int) (inp out : List PlacedGlider) (d : Data) : Bool :=
  match inp.getLast?, out.getLast?, inp.head?, out.head? with
  | some a, some b, some c, some e => decide (d.T < d.edges.length) && envGo w b e a c d.edges
  | _, _, _, _ => false

theorem envelope_of (w : Int) (inp out : List PlacedGlider) (d : Data) (h : envB w inp out d = true) :
    Envelope w d.T (edgeL d) (edgeR d) inp out := by
  unfold envB at h
  split at h
  · rename_i a b c e ha hb hc he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro t ht
    have hl : t < d.edges.length := by omega
    have z := envGo_spec w b e d.edges a c h.2 t _ (List.getElem?_eq_getElem hl)
    have eR : edgeR d t = (d.edges[t]).2 := by unfold edgeR; rw [List.getElem?_eq_getElem hl]; rfl
    have eL : edgeL d t = (d.edges[t]).1 := by unfold edgeL; rw [List.getElem?_eq_getElem hl]; rfl
    constructor
    · intro a' b' ea eb
      rw [ha] at ea; rw [hb] at eb
      cases ea; cases eb; rw [eR]; exact z.1
    · intro a' b' ea eb
      rw [hc] at ea; rw [he] at eb
      cases ea; cases eb; rw [eL]; exact z.2
  · exact Bool.noConfusion h

end Check

end Rule110
