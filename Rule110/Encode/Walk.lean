import Rule110.Encode.Blocks

namespace Rule110

def BlockTable.phasesR (T : BlockTable) : List Block → Nat → List Nat
  | [], _ => []
  | b :: bs, p => p :: T.phasesR bs ((T.data b).phaseRight p)

def BlockTable.phasesL (T : BlockTable) : List Block → Nat → List Nat
  | [], _ => []
  | b :: bs, p => p :: T.phasesL bs ((T.data b).phaseLeft p)

def BlockTable.endR (T : BlockTable) : List Block → Nat → Nat
  | [], p => p
  | b :: bs, p => T.endR bs ((T.data b).phaseRight p)

def BlockTable.endL (T : BlockTable) : List Block → Nat → Nat
  | [], p => p
  | b :: bs, p => T.endL bs ((T.data b).phaseLeft p)

theorem BlockTable.walkRight_eq (T : BlockTable) (bs : List Block) (p : Nat) :
    T.walkRight bs p = ((bs.zip (T.phasesR bs p)).map fun bq => (T.data bq.1).row bq.2, T.endR bs p) := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp [BlockTable.walkRight, BlockTable.phasesR, BlockTable.endR, ih]

theorem BlockTable.walkLeft_eq (T : BlockTable) (bs : List Block) (p : Nat) :
    T.walkLeft bs p = ((bs.zip (T.phasesL bs p)).map fun bq => (T.data bq.1).row bq.2, T.endL bs p) := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp [BlockTable.walkLeft, BlockTable.phasesL, BlockTable.endL, ih]

theorem BlockTable.phasesR_append (T : BlockTable) (a b : List Block) (p : Nat) :
    T.phasesR (a ++ b) p = T.phasesR a p ++ T.phasesR b (T.endR a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons x a ih => simp [BlockTable.phasesR, BlockTable.endR, ih]

theorem BlockTable.phasesL_append (T : BlockTable) (a b : List Block) (p : Nat) :
    T.phasesL (a ++ b) p = T.phasesL a p ++ T.phasesL b (T.endL a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons x a ih => simp [BlockTable.phasesL, BlockTable.endL, ih]

theorem BlockTable.endR_append (T : BlockTable) (a b : List Block) (p : Nat) :
    T.endR (a ++ b) p = T.endR b (T.endR a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons x a ih => simp [BlockTable.endR, ih]

theorem BlockTable.endL_append (T : BlockTable) (a b : List Block) (p : Nat) :
    T.endL (a ++ b) p = T.endL b (T.endL a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons x a ih => simp [BlockTable.endL, ih]

theorem BlockTable.walkRight_snd (T : BlockTable) (a : List Block) (p : Nat) :
    (T.walkRight a p).2 = T.endR a p := by
  rw [T.walkRight_eq]

theorem BlockTable.walkRight_append (T : BlockTable) (a b : List Block) (p : Nat) :
    T.walkRight (a ++ b) p = ((T.walkRight a p).1 ++ (T.walkRight b (T.endR a p)).1, T.endR (a ++ b) p) := by
  induction a generalizing p with
  | nil =>
    show T.walkRight b p = ([] ++ (T.walkRight b p).1, T.endR b p)
    rw [← T.walkRight_snd, List.nil_append]
  | cons x a ih => simp [BlockTable.walkRight, BlockTable.endR, ih]

theorem BlockTable.periodicAux_spec (T : BlockTable) (walk : BlockTable → List Block → Nat → List (List Bool) × Nat)
    (en : List Block → Nat → Nat)
    (hw : ∀ a b p, walk T (a ++ b) p = ((walk T a p).1 ++ (walk T b (en a p)).1, en (a ++ b) p))
    (hend : ∀ a p, (walk T a p).2 = en a p)
    (_hnil : ∀ p, en [] p = p)
    (happ : ∀ a b p, en (a ++ b) p = en b (en a p))
    (seq : List Block) (P p0 : Nat) :
    ∀ fuel p R, T.periodicAux walk seq P p0 fuel p = some R →
      ∃ k, 1 ≤ k ∧ R = (walk T (List.replicate k seq).flatten p).1 ∧ en (List.replicate k seq).flatten p % P = p0 % P := by
  intro fuel
  induction fuel with
  | zero => intro p R h; simp [BlockTable.periodicAux] at h
  | succ fuel ih =>
    intro p R h
    simp only [BlockTable.periodicAux] at h
    by_cases hc : (walk T seq p).2 % P = p0 % P
    · rw [ite_eq_left hc] at h
      refine ⟨1, Nat.le_refl _, ?_, ?_⟩
      · simp at h ⊢; rw [← h]
      · simp [← hend]; exact hc
    · rw [ite_eq_right hc] at h
      obtain ⟨R', hR', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨k, hk, e1, e2⟩ := ih _ _ hR'
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [List.replicate_succ, List.flatten_cons, hw, ← hend, e1]
      · rw [hend seq p] at e2
        rw [List.replicate_succ, List.flatten_cons, happ]; exact e2

theorem phase_shift (g : Block → Nat → Nat) (c : Block → Nat) (P : Nat) (en : List Block → Nat → Nat)
    (hnil : ∀ p, en [] p = p) (hcons : ∀ b bs p, en (b :: bs) p = en bs (g b p)) :
    ∀ seq : List Block, (∀ b ∈ seq, ∀ p, g b p = (p + c b) % P) → ∀ p, en seq p % P = (p + (seq.map c).sum) % P
  | [], _, p => by simp [hnil]
  | b :: bs, h, p => by
    rw [hcons, phase_shift g c P en hnil hcons bs (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      h b List.mem_cons_self, Nat.mod_add_mod, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem sum_map_replicate (f : Block → Nat) (l : List Block) :
    ∀ k, ((List.replicate k l).flatten.map f).sum = k * (l.map f).sum
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, sum_map_replicate f l k,
      Nat.succ_mul, Nat.add_comm]

theorem BlockTable.periodic_some (T : BlockTable) (walk : BlockTable → List Block → Nat → List (List Bool) × Nat)
    (en : List Block → Nat → Nat) (hend : ∀ a p, (walk T a p).2 = en a p) (seq : List Block) (hne : seq ≠ [])
    (P S : Nat) (hP : 0 < P) (hper : ∀ b ∈ seq, (T.data b).period = P)
    (hshift : ∀ p, en seq p % P = (p + S) % P) (p0 : Nat) :
    ∃ tail, T.periodic walk seq p0 = some ((walk T seq p0).1 ++ tail) := by
  have aux : ∀ fuel p, (∃ k, 1 ≤ k ∧ k ≤ fuel ∧ (p + k * S) % P = p0 % P) →
      ∃ tail, T.periodicAux walk seq P p0 fuel p = some ((walk T seq p).1 ++ tail) := by
    intro fuel
    induction fuel with
    | zero => rintro p ⟨k, h1, h2, -⟩; omega
    | succ fuel ih =>
      rintro p ⟨k, h1, h2, h3⟩
      simp only [BlockTable.periodicAux]
      by_cases hc : (walk T seq p).2 % P = p0 % P
      · rw [ite_eq_left hc]; exact ⟨[], by simp⟩
      · rw [ite_eq_right hc]
        have hp : (walk T seq p).2 % P = (p + S) % P := by rw [hend]; exact hshift p
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hj : j ≠ 0 := by
          rintro rfl
          exact hc (by rw [hp, ← h3, Nat.zero_add, Nat.one_mul])
        obtain ⟨tail, ht⟩ := ih (walk T seq p).2 ⟨j, by omega, by omega, by
          rw [← h3, Nat.add_mod, hp, ← Nat.add_mod, Nat.succ_mul]; congr 1; omega⟩
        rw [ht]; exact ⟨_, rfl⟩
  cases seq with
  | nil => exact absurd rfl hne
  | cons b bs =>
    unfold BlockTable.periodic
    simp only [List.head?_cons]
    rw [hper b List.mem_cons_self]
    exact aux P p0 ⟨P, hP, Nat.le_refl _, Nat.add_mul_mod_self_left p0 P S⟩

end Rule110
