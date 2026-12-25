import Rule110.Ether.Class
import Rule110.Ether.Flight
import Rule110.Clusters.Placed

namespace Rule110

def clearance : Int := 16

def pairGap : Int := 32

def slotBound : Int := 8000

def rowOf : List PlacedGlider → Row
  | [] => etherAt 0
  | g :: gs => Crossing.row g.leftPhase (g :: gs)

def leftEther : List PlacedGlider → Int
  | [] => 0
  | g :: _ => g.leftPhase

def rightEther : List PlacedGlider → Int
  | [] => 0
  | [g] => g.rightPhase
  | _ :: g :: gs => rightEther (g :: gs)

def Slow (e : Nat → Int) (T : Nat) : Prop := ∀ t, t < T → e t - 1 ≤ e (t + 1) ∧ e (t + 1) ≤ e t + 1

structure Meeting (T : Nat) (eL eR : Nat → Int) (inp out : List PlacedGlider) : Prop where
  inJoined : Free.Joined inp
  inOrder : Free.Apart 0 inp
  outJoined : Free.Joined out
  outFlies : Free.Flies out
  outOrder : ∀ n, Free.Apart 0 (out.map (advanceN n))
  run : evolve T (rowOf inp) = rowOf out
  leftSlow : Slow eL T
  rightSlow : Slow eR T
  outside : ∀ t, t ≤ T → ∀ i,
    (i < eL t → evolve t (rowOf inp) i = etherRow (i + leftEther inp + 4 * t)) ∧
    (eR t ≤ i → evolve t (rowOf inp) i = etherRow (i + rightEther inp + 4 * t))
  quiet : ∀ t, t ≤ T → ∀ j, spatial (evolve t (rowOf inp)) j spatialF.length ≠ spatialF
  inNonempty : inp ≠ []
  outNonempty : out ≠ []
  edgesOrdered : ∀ t, t ≤ T → eL t ≤ eR t
  edgeFirst : ∀ g, out.head? = some g → eL T ≤ g.lo
  edgeLast : ∀ g, out.getLast? = some g → g.hi ≤ eR T

def FliesFor (n : Nat) (gs : List PlacedGlider) : Prop :=
  ∀ k, k ≤ n → evolve k (rowOf gs) = rowOf (gs.map (advanceN k))

def Same (xs ys : List PlacedGlider) : Prop :=
  ∃ (n m : Nat) (X : Int), xs.map (advanceN n) = (ys.map (advanceN m)).map (Meeting.slide X)

def Over (a b : PlacedGlider) (r : Int) : Prop := ∃ o, overBetween a b = some o ∧ o % 4 = r

def Up (a b : PlacedGlider) (r : Int) : Prop := ∃ u, upBetween 0 a b = some u ∧ u % 6 = r

def PathUp : List PlacedGlider → Int → Prop
  | a :: b :: rest, r => ∃ u, upBetween 0 a b = some u ∧ PathUp (b :: rest) (r - u)
  | _, r => r % 6 = 0

def OverAt (a b : PlacedGlider) (right : Bool) (r : Int) : Prop :=
  ∃ x y, a.col right = some x ∧ b.col right = some y ∧ (y - x) % 2 = 0 ∧ overOf (y - x) % 4 = r

def UpAt (a : PlacedGlider) (s : Int) (ra : Bool) (b : PlacedGlider) (t : Int) (rb : Bool) (off r : Int) : Prop :=
  ∃ x y, a.upKey s ra = some x ∧ b.upKey t rb = some y ∧ (y - x + off) % 14 = 0 ∧ (y - x + off) / 14 % 6 = r

def cluster (bs : List Block) : List PlacedGlider := (blockDesign.chain bs).tail.map Part.toPlaced

def ossifiers : List PlacedGlider := (blockDesign.leftParts (leftBlocks 0).reverse 0 0 []).map Part.toPlaced

def tapeMiddle : Sym → Int
  | .Y => 18
  | .N => 10

def TapeChar (s : Sym) (l : List PlacedGlider) : Prop :=
  ∃ a b c d, l = [a, b, c, d] ∧ a.kind = .C2 ∧ b.kind = .C2 ∧ c.kind = .C2 ∧ d.kind = .C2 ∧ Free.Joined l ∧
    overBetween a b = some 18 ∧ overBetween b c = some (tapeMiddle s) ∧ overBetween c d = some 14

def Single (k : GliderKind) (l : List PlacedGlider) : Prop := ∃ g, l = [g] ∧ g.kind = k

def Across (c : PlacedGlider → PlacedGlider → Prop) (l r : List PlacedGlider) : Prop :=
  ∃ a b, l.getLast? = some a ∧ r.head? = some b ∧ c a b

def Clear (l r : List PlacedGlider) : Prop :=
  Free.Flies l ∧ Free.Flies r ∧ ∃ a b, l.getLast? = some a ∧ r.head? = some b ∧
    ∀ m, m ≤ Free.period a b → 4 ≤ Free.gap a b m

def AtRaw (v : Int) (l r : List PlacedGlider) : Prop := ∃ a, l.getLast? = some a ∧ PathUp (a :: r.take 4) v

def Collides (L R : List PlacedGlider → Prop) (c : List PlacedGlider → List PlacedGlider → Prop)
    (Q : List PlacedGlider → List PlacedGlider → Nat → (Nat → Int) → (Nat → Int) → List PlacedGlider → Prop) : Prop :=
  ∃ l r, L l ∧ R r ∧ c l r ∧ Clear l r ∧ ∃ T eL eR out, Meeting T eL eR (l ++ r) out ∧ Q l r T eL eR out

def LeftClear (eL : Nat → Int) (T : Nat) (g : PlacedGlider) : Prop := ∀ t, t ≤ T → (advanceN t g).hi + clearance ≤ eL t

def Envelope (w : Int) (T : Nat) (eL eR : Nat → Int) (inp out : List PlacedGlider) : Prop :=
  ∀ t, t ≤ T →
    (∀ a b, inp.getLast? = some a → out.getLast? = some b → eR t ≤ max (advanceN t a).hi b.hi + w) ∧
    (∀ a b, inp.head? = some a → out.head? = some b → min (advanceN t a).lo b.lo - w ≤ eL t)

def C2Apart (a b : PlacedGlider) : Prop :=
  Free.Joined [a, b] ∧ ∃ o, overBetween a b = some o ∧ 10 ≤ o ∧ o % 4 = 2

def A4Apart (a b : PlacedGlider) : Prop :=
  Free.Joined [a, b] ∧ ∃ u, upBetween 0 a b = some u ∧ 71 ≤ u ∧ u % 6 = 5

def ColStep (a b : PlacedGlider) (r : Int) : Prop :=
  ∃ x y, a.col false = some x ∧ b.col false = some y ∧ (y - x) % 8 = r % 8

def Invisibles (i1 i2 : PlacedGlider) : Prop := i1.kind = .Ebar ∧ i2.kind = .Ebar ∧ Up i1 i2 1 ∧ Over i1 i2 3

def MovingData (o1 o2 : PlacedGlider) : Prop := o1.kind = .Ebar ∧ o2.kind = .Ebar ∧ Up o1 o2 4 ∧ Over o1 o2 3

def Reading (x : List PlacedGlider) (u : Int) (l out : List PlacedGlider) : Prop :=
  ∃ c1 i1 i2 a a1, l.head? = some c1 ∧ out = i1 :: i2 :: a ∧ Invisibles i1 i2 ∧ Same a x ∧ a.head? = some a1 ∧
    OverAt c1 i1 false 1 ∧ Up i2 a1 u

def AcrossTape (r : List PlacedGlider) (T : Nat) (out : List PlacedGlider) : Prop :=
  ∃ p1 i1, r.head? = some p1 ∧ out.head? = some i1 ∧ UpAt p1 0 false i1 T false 92 3

theorem advance_slide (X : Int) (p : PlacedGlider) : (Meeting.slide X p).advance = Meeting.slide X p.advance := by
  by_cases h : p.t + 1 < p.kind.returns.T
  · have a : (Meeting.slide X p).advance = ⟨p.kind, p.t + 1, h, p.d + X⟩ := dite_eq_left h
    have b : p.advance = ⟨p.kind, p.t + 1, h, p.d⟩ := dite_eq_left h
    rw [a, b]
    rfl
  · have a : (Meeting.slide X p).advance = ⟨p.kind, 0, p.kind.returns.pos, p.d + X + p.kind.returns.d⟩ := dite_eq_right h
    have b : p.advance = ⟨p.kind, 0, p.kind.returns.pos, p.d + p.kind.returns.d⟩ := dite_eq_right h
    rw [a, b]
    exact Meeting.glider_ext _ _ rfl rfl (show p.d + X + p.kind.returns.d = p.d + p.kind.returns.d + X by omega)

theorem advanceN_slide (X : Int) (n : Nat) (p : PlacedGlider) :
    advanceN n (Meeting.slide X p) = Meeting.slide X (advanceN n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    show advanceN n (Meeting.slide X p).advance = Meeting.slide X (advanceN n p.advance)
    rw [advance_slide, ih]

theorem map_advanceN_slide (X : Int) (n : Nat) (l : List PlacedGlider) :
    (l.map (Meeting.slide X)).map (advanceN n) = (l.map (advanceN n)).map (Meeting.slide X) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro p _
  exact advanceN_slide X n p

theorem advanceN_plus (a b : Nat) (p : PlacedGlider) : advanceN (a + b) p = advanceN a (advanceN b p) := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih => exact ih p.advance

theorem map_advanceN_plus (a b : Nat) (l : List PlacedGlider) :
    l.map (advanceN (a + b)) = (l.map (advanceN b)).map (advanceN a) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  exact advanceN_plus a b p

theorem advance_injective {p q : PlacedGlider} (h : p.advance = q.advance) : p = q := by
  obtain ⟨k, t, ht, d⟩ := p
  obtain ⟨k', t', ht', d'⟩ := q
  have kind : ∀ g : PlacedGlider, g.advance.kind = g.kind := by
    intro g; unfold PlacedGlider.advance; split <;> rfl
  have hk : k = k' := by
    have := congrArg PlacedGlider.kind h
    rwa [kind, kind] at this
  subst hk
  have time : ∀ g : PlacedGlider, g.advance.t = if g.t + 1 < g.kind.returns.T then g.t + 1 else 0 := by
    intro g; by_cases c : g.t + 1 < g.kind.returns.T <;> simp [PlacedGlider.advance, c]
  have place : ∀ g : PlacedGlider, g.advance.d = if g.t + 1 < g.kind.returns.T then g.d else g.d + g.kind.returns.d := by
    intro g; by_cases c : g.t + 1 < g.kind.returns.T <;> simp [PlacedGlider.advance, c]
  have h1 := congrArg PlacedGlider.t h
  have h2 := congrArg PlacedGlider.d h
  rw [time, time] at h1
  rw [place, place] at h2
  dsimp only at h1 h2
  have e : t = t' ∧ d = d' := by
    by_cases c : t + 1 < k.returns.T <;> by_cases c' : t' + 1 < k.returns.T <;>
      simp only [c, c', ↓reduceIte] at h1 h2 <;> omega
  exact Meeting.glider_ext _ _ rfl e.1 e.2

theorem advanceN_injective (n : Nat) {p q : PlacedGlider} (h : advanceN n p = advanceN n q) : p = q := by
  induction n generalizing p q with
  | zero => exact h
  | succ n ih => exact advance_injective (ih h)

theorem map_advanceN_injective (n : Nat) :
    ∀ l l' : List PlacedGlider, l.map (advanceN n) = l'.map (advanceN n) → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [advanceN_injective n h.1, map_advanceN_injective n l l' h.2]

theorem slide_leftPhase (X : Int) (a : PlacedGlider) : (Meeting.slide X a).leftPhase = a.leftPhase - X := by
  show a.kind.gdef.pl + 4 * (a.t : Int) - (a.d + X) = a.kind.gdef.pl + 4 * (a.t : Int) - a.d - X
  omega

theorem slide_rightPhase (X : Int) (a : PlacedGlider) : (Meeting.slide X a).rightPhase = a.rightPhase - X := by
  show a.kind.gdef.pr + 4 * (a.t : Int) - (a.d + X) = a.kind.gdef.pr + 4 * (a.t : Int) - a.d - X
  omega

theorem row_slide (X : Int) : ∀ (l : List PlacedGlider) (P i : Int),
    Crossing.row (P - X) (l.map (Meeting.slide X)) i = Crossing.row P l (i - X)
  | [], P, i => by
    show etherRow (i + (P - X)) = etherRow (i - X + P)
    congr 1
    omega
  | a :: l, P, i => by
    have c : ∀ (Q j : Int) (g : PlacedGlider) (rest : List PlacedGlider), Crossing.row Q (g :: rest) j =
        if j < g.lo then etherRow (j + Q) else if j < g.hi then g.entry.2.1.testBit (j - g.lo).toNat
        else Crossing.row g.rightPhase rest j := fun _ _ _ _ => rfl
    have lo : (Meeting.slide X a).lo = a.lo + X := by
      show a.d + X + a.entry.1 = a.d + a.entry.1 + X
      omega
    have hi : (Meeting.slide X a).hi = a.hi + X := by
      show (Meeting.slide X a).lo + (a.entry.2.2 : Int) = a.lo + (a.entry.2.2 : Int) + X
      omega
    have rp := slide_rightPhase X a
    have en : (Meeting.slide X a).entry = a.entry := rfl
    rw [List.map_cons, c, c, lo, hi, rp, en, row_slide X l a.rightPhase i]
    by_cases h1 : i - X < a.lo
    · rw [ite_eq_left h1, ite_eq_left (show i < a.lo + X by omega)]
      congr 1
      omega
    · rw [ite_eq_right h1, ite_eq_right (show ¬ i < a.lo + X by omega)]
      by_cases h2 : i - X < a.hi
      · rw [ite_eq_left h2, ite_eq_left (show i < a.hi + X by omega), show i - (a.lo + X) = i - X - a.lo by omega]
      · rw [ite_eq_right h2, ite_eq_right (show ¬ i < a.hi + X by omega)]

theorem rowOf_slide (X : Int) {l : List PlacedGlider} (h : l ≠ []) :
    rowOf (l.map (Meeting.slide X)) = shiftRow (rowOf l) X := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l =>
    funext i
    show Crossing.row (Meeting.slide X a).leftPhase ((a :: l).map (Meeting.slide X)) i =
      Crossing.row a.leftPhase (a :: l) (i - X)
    rw [slide_leftPhase, row_slide]

theorem joined_slide (X : Int) : ∀ l : List PlacedGlider, Free.Joined l → Free.Joined (l.map (Meeting.slide X))
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    refine ⟨?_, joined_slide X (b :: rest) h.2⟩
    rw [slide_rightPhase, slide_leftPhase]
    have := h.1
    omega

theorem apart_slide (X c : Int) : ∀ l : List PlacedGlider, Free.Apart c l → Free.Apart c (l.map (Meeting.slide X))
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    refine ⟨?_, apart_slide X c (b :: rest) h.2⟩
    have h1 : a.d + a.entry.1 + (a.entry.2.2 : Int) + c ≤ b.d + b.entry.1 := h.1
    show a.d + X + a.entry.1 + (a.entry.2.2 : Int) + c ≤ b.d + X + b.entry.1
    omega

theorem spatial_slide (x : Row) (X j : Int) (n : Nat) : spatial (shiftRow x X) j n = spatial x (j - X) n := by
  unfold spatial
  apply List.map_congr_left
  intro k _
  show x (j + Int.ofNat k - X) = x (j - X + Int.ofNat k)
  congr 1
  omega

theorem rightEther_map (f : PlacedGlider → PlacedGlider) (a : PlacedGlider) (l : List PlacedGlider) :
    ∃ z, rightEther (a :: l) = z.rightPhase ∧ rightEther ((a :: l).map f) = (f z).rightPhase := by
  induction l generalizing a with
  | nil => exact ⟨a, rfl, rfl⟩
  | cons b l ih => exact ih b

theorem arrive {inp gs : List PlacedGlider} {n m : Nat} {X : Int} (hne : inp ≠ []) (hg : FliesFor n gs)
    (hi : FliesFor m inp) (e : gs.map (advanceN n) = (inp.map (advanceN m)).map (Meeting.slide X)) :
    gs.map (advanceN (n - m)) = (inp.map (advanceN (m - n))).map (Meeting.slide X) ∧
      ∀ j, evolve (n - m + j) (rowOf gs) = shiftRow (evolve (m - n + j) (rowOf inp)) X := by
  have e0 : gs.map (advanceN (n - m)) = (inp.map (advanceN (m - n))).map (Meeting.slide X) := by
    apply map_advanceN_injective (min n m)
    rw [map_advanceN_slide, ← map_advanceN_plus, ← map_advanceN_plus,
      show min n m + (n - m) = n by omega, show min n m + (m - n) = m by omega]
    exact e
  have ne : inp.map (advanceN (m - n)) ≠ [] := by simpa using hne
  refine ⟨e0, fun j => ?_⟩
  have start : evolve (n - m) (rowOf gs) = shiftRow (evolve (m - n) (rowOf inp)) X := by
    rw [hg (n - m) (by omega), e0, rowOf_slide X ne, hi (m - n) (by omega)]
  rw [Nat.add_comm (n - m), evolve_add, start, evolve_shift, ← evolve_add, Nat.add_comm j]

theorem transport {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (h : Meeting T eL eR inp out)
    (gs : List PlacedGlider) (n m : Nat) (X : Int) (hj : Free.Joined gs)
    (ho : Free.Apart 0 gs) (hg : FliesFor n gs) (hi : FliesFor m inp)
    (hq : ∀ k, k ≤ n → ∀ j, spatial (evolve k (rowOf gs)) j spatialF.length ≠ spatialF)
    (hf : m < n → ∃ fL fR : Nat → Int, Slow fL (n - m) ∧ Slow fR (n - m) ∧ fL (n - m) = eL 0 + X ∧
      fR (n - m) = eR 0 + X ∧ (∀ k, k ≤ n - m → fL k ≤ fR k) ∧ ∀ k, k ≤ n - m → ∀ i,
        (i < fL k → evolve k (rowOf gs) i = etherRow (i + leftEther gs + 4 * k)) ∧
        (fR k ≤ i → evolve k (rowOf gs) i = etherRow (i + rightEther gs + 4 * k)))
    (hm : m ≤ T) (e : gs.map (advanceN n) = (inp.map (advanceN m)).map (Meeting.slide X)) :
    ∃ eL' eR', Meeting (n + (T - m)) eL' eR' gs (out.map (Meeting.slide X)) ∧
      ∀ t, t ≤ T - m → eL' (n + t) = eL (m + t) + X ∧ eR' (n + t) = eR (m + t) + X := by
  have hne : inp ≠ [] := h.inNonempty
  have hno : out ≠ [] := h.outNonempty
  obtain ⟨e0, key⟩ := arrive hne hg hi e
  have phases : (leftEther gs + 4 * ((n - m : Nat) : Int) - (leftEther inp + 4 * ((m - n : Nat) : Int) - X)) % 14 = 0 ∧
      (rightEther gs + 4 * ((n - m : Nat) : Int) - (rightEther inp + 4 * ((m - n : Nat) : Int) - X)) % 14 = 0 := by
    cases inp with
    | nil => exact absurd rfl hne
    | cons a l =>
      cases gs with
      | nil => simp at e0
      | cons g gl =>
        constructor
        · have h1 : (advanceN (n - m) g).leftPhase = (Meeting.slide X (advanceN (m - n) a)).leftPhase :=
            congrArg leftEther e0
          rw [slide_leftPhase] at h1
          have x := (Free.advanceN_sides (n - m) g).2
          have y := (Free.advanceN_sides (m - n) a).2
          show (g.leftPhase + 4 * ((n - m : Nat) : Int) - (a.leftPhase + 4 * ((m - n : Nat) : Int) - X)) % 14 = 0
          omega
        · obtain ⟨z, z1, z2⟩ := rightEther_map (advanceN (n - m)) g gl
          obtain ⟨w, w1, w2⟩ := rightEther_map (fun p => Meeting.slide X (advanceN (m - n) p)) a l
          rw [e0, List.map_map] at z2
          have h1 : (advanceN (n - m) z).rightPhase = (Meeting.slide X (advanceN (m - n) w)).rightPhase :=
            z2.symm.trans w2
          rw [slide_rightPhase] at h1
          have x := (Free.advanceN_sides (n - m) z).1
          have y := (Free.advanceN_sides (m - n) w).1
          rw [z1, w1]
          omega
  obtain ⟨fL, fR, sL, sR, jL, jR, ord, before⟩ : ∃ fL fR : Nat → Int, Slow fL (n - m) ∧ Slow fR (n - m) ∧
      fL (n - m) = eL (m - n) + X ∧ fR (n - m) = eR (m - n) + X ∧ (∀ k, k ≤ n - m → fL k ≤ fR k) ∧
      ∀ k, k ≤ n - m → ∀ i,
        (i < fL k → evolve k (rowOf gs) i = etherRow (i + leftEther gs + 4 * k)) ∧
        (fR k ≤ i → evolve k (rowOf gs) i = etherRow (i + rightEther gs + 4 * k)) := by
    by_cases c : m < n
    · rw [show m - n = 0 by omega]
      exact hf c
    · refine ⟨fun _ => eL (m - n) + X, fun _ => eR (m - n) + X, fun t ht => absurd ht (by omega), fun t ht => absurd ht (by omega),
        rfl, rfl, fun _ _ => ?_, fun k hk i => ?_⟩
      · have := h.edgesOrdered (m - n) (by omega)
        dsimp only
        omega
      have k0 : k = 0 := by omega
      subst k0
      have at0 := key 0
      rw [show n - m + 0 = 0 by omega, Nat.add_zero] at at0
      have o := h.outside (m - n) (by omega) (i - X)
      rw [at0]
      refine ⟨fun hi' => ?_, fun hi' => ?_⟩
      · have hi'' : i < eL (m - n) + X := hi'
        change evolve (m - n) (rowOf inp) (i - X) = _
        rw [o.1 (by omega)]
        apply etherRow_congr
        have := phases.1
        omega
      · have hi'' : eR (m - n) + X ≤ i := hi'
        change evolve (m - n) (rowOf inp) (i - X) = _
        rw [o.2 (by omega)]
        apply etherRow_congr
        have := phases.2
        omega
  have slow : ∀ (f g : Nat → Int), Slow f (n - m) → Slow g T → f (n - m) = g (m - n) + X →
      Slow (fun k => if k ≤ n - m then f k else g (m - n + (k - (n - m))) + X) (n + (T - m)) := by
    intro f g sf sg join t ht
    dsimp only
    by_cases c1 : t + 1 ≤ n - m
    · rw [ite_eq_left (show t ≤ n - m by omega), ite_eq_left c1]
      exact sf t (by omega)
    · by_cases c2 : t ≤ n - m
      · have et : t = n - m := by omega
        rw [ite_eq_left c2, ite_eq_right c1, et, join, show m - n + (n - m + 1 - (n - m)) = m - n + 1 by omega]
        have := sg (m - n) (by omega)
        omega
      · rw [ite_eq_right c2, ite_eq_right (show ¬ t + 1 ≤ n - m by omega),
          show m - n + (t + 1 - (n - m)) = m - n + (t - (n - m)) + 1 by omega]
        have := sg (m - n + (t - (n - m))) (by omega)
        omega
  have joins : ∀ t, t ≤ T - m →
      (if n + t ≤ n - m then fL (n + t) else eL (m - n + (n + t - (n - m))) + X) = eL (m + t) + X ∧
      (if n + t ≤ n - m then fR (n + t) else eR (m - n + (n + t - (n - m))) + X) = eR (m + t) + X := by
    intro t ht
    by_cases c : n + t ≤ n - m
    · rw [ite_eq_left c, ite_eq_left c, show n + t = n - m by omega, jL, jR, show m - n = m + t by omega]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right c, ite_eq_right c, show m - n + (n + t - (n - m)) = m + t by omega]
      exact ⟨rfl, rfl⟩
  have ends := joins (T - m) (Nat.le_refl _)
  rw [show m + (T - m) = T by omega] at ends
  refine ⟨fun k => if k ≤ n - m then fL k else eL (m - n + (k - (n - m))) + X,
    fun k => if k ≤ n - m then fR k else eR (m - n + (k - (n - m))) + X, ?_, joins⟩
  refine ⟨hj, ho, joined_slide X out h.outJoined, ?_, ?_, ?_, slow fL eL sL h.leftSlow jL,
    slow fR eR sR h.rightSlow jR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases out with
    | nil => exact absurd rfl hno
    | cons b bs =>
      have fl : ∀ k, evolve k (rowOf (b :: bs)) = rowOf ((b :: bs).map (advanceN k)) := h.outFlies
      intro k
      show evolve k (rowOf ((b :: bs).map (Meeting.slide X))) =
        rowOf (((b :: bs).map (Meeting.slide X)).map (advanceN k))
      have ne2 : (b :: bs).map (advanceN k) ≠ [] := by simp
      rw [map_advanceN_slide, rowOf_slide X hno, rowOf_slide X ne2, evolve_shift, fl]
  · intro k
    rw [map_advanceN_slide]
    exact apart_slide X 0 _ (h.outOrder k)
  · have k := key (T - (m - n))
    rw [show n - m + (T - (m - n)) = n + (T - m) by omega, show m - n + (T - (m - n)) = T by omega, h.run] at k
    rw [k, rowOf_slide X hno]
  · intro t ht i
    by_cases c : t ≤ n - m
    · rw [ite_eq_left c, ite_eq_left c]
      exact before t c i
    · rw [ite_eq_right c, ite_eq_right c]
      have k := key (t - (n - m))
      rw [show n - m + (t - (n - m)) = t by omega] at k
      have o := h.outside (m - n + (t - (n - m))) (by omega) (i - X)
      rw [k]
      refine ⟨fun hi' => ?_, fun hi' => ?_⟩
      · change evolve (m - n + (t - (n - m))) (rowOf inp) (i - X) = _
        rw [o.1 (by omega)]
        apply etherRow_congr
        have := phases.1
        omega
      · change evolve (m - n + (t - (n - m))) (rowOf inp) (i - X) = _
        rw [o.2 (by omega)]
        apply etherRow_congr
        have := phases.2
        omega
  · intro t ht j
    by_cases c : t ≤ n
    · exact hq t c j
    · have k := key (t - (n - m))
      rw [show n - m + (t - (n - m)) = t by omega] at k
      rw [k, spatial_slide]
      exact h.quiet _ (by omega) _
  · intro c
    have : gs = [] := c
    subst this
    exact hne (by simpa using e.symm)
  · simpa using hno
  · intro t ht
    by_cases c : t ≤ n - m
    · rw [ite_eq_left c, ite_eq_left c]
      exact ord t c
    · rw [ite_eq_right c, ite_eq_right c]
      have := h.edgesOrdered (m - n + (t - (n - m))) (by omega)
      omega
  · intro g hg
    rw [List.head?_map, Option.map_eq_some_iff] at hg
    obtain ⟨o, ho1, rfl⟩ := hg
    have := h.edgeFirst o ho1
    have lo : (Meeting.slide X o).lo = o.lo + X := by
      show o.d + X + o.entry.1 = o.d + o.entry.1 + X
      omega
    rw [ends.1, lo]
    omega
  · intro g hg
    rw [List.getLast?_map, Option.map_eq_some_iff] at hg
    obtain ⟨o, ho1, rfl⟩ := hg
    have := h.edgeLast o ho1
    have hi : (Meeting.slide X o).hi = o.hi + X := by
      show o.d + X + o.entry.1 + (o.entry.2.2 : Int) = o.d + o.entry.1 + (o.entry.2.2 : Int) + X
      omega
    rw [ends.2, hi]
    omega

theorem transport0 {T : Nat} {eL eR : Nat → Int} {inp out : List PlacedGlider} (h : Meeting T eL eR inp out)
    (gs : List PlacedGlider) (m : Nat) (X : Int) (hj : Free.Joined gs) (ho : Free.Apart 0 gs)
    (hi : FliesFor m inp) (hm : m ≤ T) (e : gs = (inp.map (advanceN m)).map (Meeting.slide X)) :
    ∃ eL' eR', Meeting (T - m) eL' eR' gs (out.map (Meeting.slide X)) ∧
      ∀ t, t ≤ T - m → eL' t = eL (m + t) + X ∧ eR' t = eR (m + t) + X := by
  have z : gs.map (advanceN 0) = gs := List.map_id' gs
  have hg : FliesFor 0 gs := by
    intro k hk
    have k0 : k = 0 := by omega
    subst k0
    rw [z]
    rfl
  have e' : gs.map (advanceN 0) = (inp.map (advanceN m)).map (Meeting.slide X) := z.trans e
  have hq : ∀ k, k ≤ 0 → ∀ j, spatial (evolve k (rowOf gs)) j spatialF.length ≠ spatialF := by
    intro k hk j
    have k0 : k = 0 := by omega
    subst k0
    have key := (arrive h.inNonempty hg hi e').2 0
    rw [show 0 - m + 0 = 0 by omega, show m - 0 + 0 = m by omega] at key
    rw [key, spatial_slide]
    exact h.quiet m hm _
  obtain ⟨eL', eR', M, E⟩ := transport h gs 0 m X hj ho hg hi hq (fun c => absurd c (Nat.not_lt_zero _)) hm e'
  refine ⟨eL', eR', ?_, fun t ht => ?_⟩
  · rw [show T - m = 0 + (T - m) by omega]
    exact M
  · have := E t ht
    rwa [Nat.zero_add] at this


theorem transport_signal (inp gs : List PlacedGlider) (n m t : Nat) (X j : Int) (hg : FliesFor n gs)
    (hi : FliesFor m inp) (hm : m ≤ t) (e : gs.map (advanceN n) = (inp.map (advanceN m)).map (Meeting.slide X))
    (h : spatial (evolve t (rowOf inp)) j spatialF.length = spatialF) :
    ∃ t' j', spatial (evolve t' (rowOf gs)) j' spatialF.length = spatialF := by
  by_cases hne : inp = []
  · subst hne
    have : gs = [] := by simpa using e
    subst this
    exact ⟨t, j, h⟩
  · have k := (arrive hne hg hi e).2 (t - (m - n))
    rw [show m - n + (t - (m - n)) = t by omega] at k
    refine ⟨n - m + (t - (m - n)), j + X, ?_⟩
    rw [k, spatial_slide, show j + X - X = j by omega]
    exact h

end Rule110
