namespace Rule110

def SamePair (v w p q : Int × Int) : Prop :=
  ∃ a b : Int, q.1 - p.1 = a * v.1 + b * w.1 ∧ q.2 - p.2 = a * v.2 + b * w.2

theorem samePair_64_01 (p q : Int × Int) : SamePair (6, 4) (0, 1) p q ↔ p.1 % 6 = q.1 % 6 := by
  constructor
  · rintro ⟨a, b, h1, -⟩; simp at h1; omega
  · intro h; exact ⟨(q.1 - p.1) / 6, q.2 - p.2 - 4 * ((q.1 - p.1) / 6), by simp; omega, by simp; omega⟩

theorem samePair_64_10 (p q : Int × Int) : SamePair (6, 4) (1, 0) p q ↔ p.2 % 4 = q.2 % 4 := by
  constructor
  · rintro ⟨a, b, -, h2⟩; simp at h2; omega
  · intro h; exact ⟨(q.2 - p.2) / 4, q.1 - p.1 - 6 * ((q.2 - p.2) / 4), by simp; omega, by simp; omega⟩

theorem samePair_32_01 (p q : Int × Int) : SamePair (3, 2) (0, 1) p q ↔ p.1 % 3 = q.1 % 3 := by
  constructor
  · rintro ⟨a, b, h1, -⟩; simp at h1; omega
  · intro h; exact ⟨(q.1 - p.1) / 3, q.2 - p.2 - 2 * ((q.1 - p.1) / 3), by simp; omega, by simp; omega⟩

theorem samePair_32_10 (p q : Int × Int) : SamePair (3, 2) (1, 0) p q ↔ p.2 % 2 = q.2 % 2 := by
  constructor
  · rintro ⟨a, b, -, h2⟩; simp at h2; omega
  · intro h; exact ⟨(q.2 - p.2) / 2, q.1 - p.1 - 3 * ((q.2 - p.2) / 2), by simp; omega, by simp; omega⟩

theorem samePair_01_10 (p q : Int × Int) : SamePair (0, 1) (1, 0) p q :=
  ⟨q.2 - p.2, q.1 - p.1, by simp, by simp⟩

theorem samePair_64_32 (p q : Int × Int) :
    SamePair (6, 4) (3, 2) p q ↔ ∃ k : Int, q.1 - p.1 = 3 * k ∧ q.2 - p.2 = 2 * k := by
  constructor
  · rintro ⟨a, b, h1, h2⟩; exact ⟨2 * a + b, by simp at h1; omega, by simp at h2; omega⟩
  · rintro ⟨k, h1, h2⟩; exact ⟨0, k, by simp; omega, by simp; omega⟩

end Rule110
