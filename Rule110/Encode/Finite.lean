import Rule110.Encode.Blocks

namespace Rule110

structure BlockTable.AgreeMod (T T' : BlockTable) (N : Nat) : Prop where
  rowC : T.rowC = T'.rowC
  cR : T.phaseRightOfC % N = T'.phaseRightOfC % N
  cL : T.phaseLeftOfC % N = T'.phaseLeftOfC % N
  period : ∀ b, (T.data b).period = (T'.data b).period
  dvd : ∀ b, (T.data b).period ∣ N
  row : ∀ b p q, p % N = q % N → (T.data b).row p = (T'.data b).row q
  right : ∀ b p q, p % N = q % N → (T.data b).phaseRight p % N = (T'.data b).phaseRight q % N
  left : ∀ b p q, p % N = q % N → (T.data b).phaseLeft p % N = (T'.data b).phaseLeft q % N

theorem walkRight_congr {T T' : BlockTable} {N : Nat} (h : T.AgreeMod T' N) :
    ∀ (bs : List Block) (p q : Nat), p % N = q % N →
      (T.walkRight bs p).1 = (T'.walkRight bs q).1 ∧ (T.walkRight bs p).2 % N = (T'.walkRight bs q).2 % N
  | [], _, _, hpq => ⟨rfl, hpq⟩
  | b :: bs, p, q, hpq => by
    have ih := walkRight_congr h bs _ _ (h.right b p q hpq)
    simp only [BlockTable.walkRight]
    rcases e1 : T.walkRight bs ((T.data b).phaseRight p) with ⟨rs, p'⟩
    rcases e2 : T'.walkRight bs ((T'.data b).phaseRight q) with ⟨rs', p''⟩
    rw [e1, e2] at ih
    exact ⟨by rw [h.row b p q hpq, ih.1], ih.2⟩

theorem walkLeft_congr {T T' : BlockTable} {N : Nat} (h : T.AgreeMod T' N) :
    ∀ (bs : List Block) (p q : Nat), p % N = q % N →
      (T.walkLeft bs p).1 = (T'.walkLeft bs q).1 ∧ (T.walkLeft bs p).2 % N = (T'.walkLeft bs q).2 % N
  | [], _, _, hpq => ⟨rfl, hpq⟩
  | b :: bs, p, q, hpq => by
    have ih := walkLeft_congr h bs _ _ (h.left b p q hpq)
    simp only [BlockTable.walkLeft]
    rcases e1 : T.walkLeft bs ((T.data b).phaseLeft p) with ⟨rs, p'⟩
    rcases e2 : T'.walkLeft bs ((T'.data b).phaseLeft q) with ⟨rs', p''⟩
    rw [e1, e2] at ih
    exact ⟨by rw [h.row b p q hpq, ih.1], ih.2⟩

theorem periodicAux_congr {T T' : BlockTable} {N P : Nat} (hP : P ∣ N)
    (walk : BlockTable → List Block → Nat → List (List Bool) × Nat) (seq : List Block)
    (hw : ∀ p q, p % N = q % N → (walk T seq p).1 = (walk T' seq q).1 ∧ (walk T seq p).2 % N = (walk T' seq q).2 % N)
    {p0 p0' : Nat} (h0 : p0 % N = p0' % N) :
    ∀ (fuel p q : Nat), p % N = q % N →
      T.periodicAux walk seq P p0 fuel p = T'.periodicAux walk seq P p0' fuel q
  | 0, _, _, _ => rfl
  | f + 1, p, q, hpq => by
    have hwpq := hw p q hpq
    simp only [BlockTable.periodicAux]
    rcases e1 : walk T seq p with ⟨rs, p'⟩
    rcases e2 : walk T' seq q with ⟨rs', p''⟩
    rw [e1, e2] at hwpq
    obtain ⟨h1, h2⟩ := hwpq
    simp only at h1 h2
    subst h1
    have hm : p' % P = p'' % P := by
      rw [← Nat.mod_mod_of_dvd p' hP, h2, Nat.mod_mod_of_dvd p'' hP]
    have hm0 : p0 % P = p0' % P := by
      rw [← Nat.mod_mod_of_dvd p0 hP, h0, Nat.mod_mod_of_dvd p0' hP]
    simp only [hm, hm0, periodicAux_congr hP walk seq hw h0 f p' p'' h2]

theorem periodic_congr {T T' : BlockTable} {N : Nat} (h : T.AgreeMod T' N)
    (walk : BlockTable → List Block → Nat → List (List Bool) × Nat) (seq : List Block)
    (hw : ∀ p q, p % N = q % N → (walk T seq p).1 = (walk T' seq q).1 ∧ (walk T seq p).2 % N = (walk T' seq q).2 % N)
    {p0 p0' : Nat} (h0 : p0 % N = p0' % N) :
    T.periodic walk seq p0 = T'.periodic walk seq p0' := by
  unfold BlockTable.periodic
  cases seq.head? with
  | none => rfl
  | some b =>
    simp only
    rw [← h.period b]
    exact periodicAux_congr (h.dvd b) walk seq hw h0 _ _ _ h0

theorem compile_congr {T T' : BlockTable} {N : Nat} (h : T.AgreeMod T' N)
    (appendants : List (List Sym)) (tape : List Sym) :
    T.compile appendants tape = T'.compile appendants tape := by
  unfold BlockTable.compile
  cases rightBlocks appendants with
  | none => rfl
  | some right =>
    simp only
    have hc := walkRight_congr h (centralBlocks tape).tail _ _ h.cR
    rcases e1 : T.walkRight (centralBlocks tape).tail T.phaseRightOfC with ⟨rs, p⟩
    rcases e2 : T'.walkRight (centralBlocks tape).tail T'.phaseRightOfC with ⟨rs', p'⟩
    rw [e1, e2] at hc
    obtain ⟨h1, h2⟩ := hc
    simp only at h1 h2 ⊢
    rw [periodic_congr h BlockTable.walkRight right (fun p q hpq => walkRight_congr h right p q hpq) h2,
      periodic_congr h BlockTable.walkLeft _ (fun p q hpq => walkLeft_congr h _ p q hpq) h.cL, h1, h.rowC]

theorem BlockData.row_mod (d : BlockData) (p : Nat) : d.row p = d.row (p % d.period) := by
  have key : ∀ k r, d.row (r + d.period * k) = d.row r := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, d.row_periodic, ih]
  conv => lhs; rw [← Nat.mod_add_div p d.period]
  exact key _ _

theorem BlockTable.FiniteState.agree_self {T : BlockTable} {N : Nat} (h : T.FiniteState N) : T.AgreeMod T N where
  rowC := rfl
  cR := rfl
  cL := rfl
  period _ := rfl
  dvd b := (h.2 b).1
  row b p q hpq := by
    have hd := (h.2 b).1
    rw [BlockData.row_mod _ p, BlockData.row_mod _ q, ← Nat.mod_mod_of_dvd p hd, hpq, Nat.mod_mod_of_dvd q hd]
  right b p q hpq := by rw [(h.2 b).2.1 p, (h.2 b).2.1 q, hpq]
  left b p q hpq := by rw [(h.2 b).2.2 p, (h.2 b).2.2 q, hpq]

end Rule110
