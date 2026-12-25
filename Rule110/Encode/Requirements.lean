import Rule110.Encode.Walk
import Rule110.Encode.PeriodicWord
import Rule110.Encode.BlockStructure
import Rule110.Encode.Finite
import Rule110.Encode.VerticalHeight
import Rule110.Clusters.Chain
import Rule110.Machine.TagToCyclic

namespace Rule110

structure BlockDesign.Meets (D : BlockDesign) (T : BlockTable) (N : Nat) : Prop where
  table : D.table = some T
  finite : T.FiniteState N
  leftV : D.LeftVRequirement 76 80 60 43
  seams : D.SeamSpacing
  seamsJoin : D.SeamsJoin
  bOssifier : (D.gliders .B).map Part.kind = [.A4]
  cStart : D.gliders .C = [blockMove .C blockSeam]
  movingDataClass : ∀ b, b = .E ∨ b = .F → blockClassB (D.gliders b) 4 3 = true
  rightNonempty : ∀ apps right p, rightBlocks apps = some right → (T.walkRight right p).1.flatten ≠ []
  leftNonempty : ∀ v p, (T.walkLeft (leftBlocks v).reverse p).1.flatten ≠ []

theorem compile_total (D : BlockDesign) (T : BlockTable) (N : Nat) (hT : D.Meets T N) (M : TM) (cfg : TMConfig M) :
    (compile T M cfg).isSome = true := by
  obtain ⟨right, hr⟩ : ∃ right, rightBlocks (cyclicOfTM M cfg).appendants = some right := by
    have h := first_appendant_nonempty M cfg
    unfold CyclicTagSystem.app at h
    cases ha : (cyclicOfTM M cfg).appendants with
    | nil => rw [ha] at h; exact absurd rfl h
    | cons a rest =>
      rw [ha] at h
      exact Option.isSome_iff_exists.mp (check_rightBlocks_some_of_first_nonempty a rest (by simpa using h))
  have shape := fun b => D.data_shape hT.table b
  let r : Block → Nat := fun b => Classical.choose (shape b).2
  have hsh : ∀ b p, (T.data b).phaseRight p = (p + r b) % b.cycle ∧
      (T.data b).phaseLeft p = (p + D.leftOffset b) % b.cycle := fun b => Classical.choose_spec (shape b).2
  have hchain := rightBlocks_chain _ right hr
  have hcyc : ∀ b, BlockDesign.ChainBlock b → b.cycle = GliderKind.Ebar.returns.T := by
    intro b hb
    obtain ⟨h1, h2, h3⟩ := hb
    cases b <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
  have hne : right ≠ [] := by
    intro h; subst h; unfold rightBlocks at hr; split at hr <;> simp at hr
  have hR : ∀ p, ∃ tail, T.periodic BlockTable.walkRight right p = some ((T.walkRight right p).1 ++ tail) :=
    T.periodic_some BlockTable.walkRight T.endR (fun a p => T.walkRight_snd a p) right hne
      GliderKind.Ebar.returns.T (right.map r).sum GliderKind.Ebar.returns.pos
      (fun b hb => by rw [(shape b).1, hcyc b (hchain b hb)])
      (phase_shift (fun b p => (T.data b).phaseRight p) r _ T.endR (fun _ => rfl) (fun _ _ _ => rfl) right
        (fun b hb p => (hsh b p).1.trans (by rw [hcyc b (hchain b hb)])))
  have hab : ∀ b ∈ (leftBlocks (leftV (cyclicOfTM M cfg).appendants)).reverse, b.cycle = GliderKind.A.returns.T := by
    intro b hb
    cases b <;> first | rfl | (simp [leftBlocks, List.mem_replicate] at hb)
  have hL : ∀ p, ∃ tail,
      T.periodic BlockTable.walkLeft (leftBlocks (leftV (cyclicOfTM M cfg).appendants)).reverse p
        = some ((T.walkLeft (leftBlocks (leftV (cyclicOfTM M cfg).appendants)).reverse p).1 ++ tail) :=
    T.periodic_some BlockTable.walkLeft T.endL (fun a p => by rw [T.walkLeft_eq]) _ (by simp [leftBlocks])
      GliderKind.A.returns.T (((leftBlocks (leftV (cyclicOfTM M cfg).appendants)).reverse).map D.leftOffset).sum
      GliderKind.A.returns.pos (fun b hb => by rw [(shape b).1, hab b hb])
      (phase_shift (fun b p => (T.data b).phaseLeft p) D.leftOffset _ T.endL (fun _ => rfl) (fun _ _ _ => rfl) _
        (fun b hb p => (hsh b p).2.trans (by rw [hab b hb])))
  unfold compile BlockTable.compile
  rw [hr]
  simp only
  generalize T.walkRight (centralBlocks (cyclicTapeOfTM M cfg)).tail T.phaseRightOfC = w
  obtain ⟨rows, pC⟩ := w
  simp only
  obtain ⟨tr, h1⟩ := hR pC
  obtain ⟨tl, h2⟩ := hL T.phaseLeftOfC
  have hr0 : ¬ ((T.walkRight right pC).1 ++ tr).flatten = [] := by
    intro h
    rw [List.flatten_append, List.append_eq_nil_iff] at h
    exact hT.rightNonempty _ _ _ hr h.1
  have hl0 : ¬ ((T.walkLeft (leftBlocks (leftV (cyclicOfTM M cfg).appendants)).reverse T.phaseLeftOfC).1
      ++ tl).reverse.flatMap (fun r => r) = [] := by
    intro h
    apply hT.leftNonempty (leftV (cyclicOfTM M cfg).appendants) T.phaseLeftOfC
    rw [List.flatten_eq_nil_iff]
    intro l hl
    rw [List.flatMap_eq_nil_iff] at h
    exact h l (by rw [List.mem_reverse]; exact List.mem_append_left _ hl)
  rw [h1, h2]
  simp only
  rw [dite_eq_right hl0, dite_eq_right hr0]
  rfl

theorem right_phase_returns (D : BlockDesign) (T : BlockTable) (hT : D.table = some T) (apps : List (List Sym))
    (right : List Block) (hr : rightBlocks apps = some right) :
    ∃ s : Nat, ∀ k p : Nat,
      T.endR (List.replicate k right).flatten p % GliderKind.Ebar.returns.T = p % GliderKind.Ebar.returns.T ↔
        GliderKind.Ebar.returns.T / Nat.gcd GliderKind.Ebar.returns.T s ∣ k := by
  have shape := fun b => D.data_shape hT b
  let r : Block → Nat := fun b => Classical.choose (shape b).2
  have hsh : ∀ b p, (T.data b).phaseRight p = (p + r b) % b.cycle ∧
      (T.data b).phaseLeft p = (p + D.leftOffset b) % b.cycle := fun b => Classical.choose_spec (shape b).2
  refine ⟨(right.map r).sum, fun k p => ?_⟩
  have hchain : ∀ b ∈ (List.replicate k right).flatten, b.cycle = GliderKind.Ebar.returns.T := by
    intro b hb
    simp only [List.mem_flatten, List.mem_replicate] at hb
    obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
    obtain ⟨h1, h2, h3⟩ := rightBlocks_chain _ _ hr b hl
    cases b <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
  rw [phase_shift (fun b p => (T.data b).phaseRight p) r GliderKind.Ebar.returns.T T.endR (fun _ => rfl)
    (fun _ _ _ => rfl) _ (fun b hb p => (hsh b p).1.trans (by rw [hchain b hb])) p, sum_map_replicate]
  have hpos : 0 < GliderKind.Ebar.returns.T := GliderKind.Ebar.returns.pos
  generalize GliderKind.Ebar.returns.T = P at hpos ⊢
  generalize (right.map r).sum = s
  have h1 : (p + k * s) % P = p % P ↔ P ∣ k * s := by
    constructor
    · intro h
      have := Nat.sub_mod_eq_zero_of_mod_eq h
      rw [Nat.add_sub_cancel_left] at this
      exact Nat.dvd_of_mod_eq_zero this
    · intro h; rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero, Nat.mod_mod]
  have h2 : P ∣ k * s ↔ P ∣ Nat.gcd P s * k := by
    rw [Nat.mul_comm (Nat.gcd P s), ← Nat.gcd_mul_left, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨Nat.dvd_mul_left P k, h⟩, fun h => h.2⟩
  rw [h1, h2, Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left P s) (Nat.gcd_pos_of_pos_left s hpos)]

theorem left_phase_returns (D : BlockDesign) (T : BlockTable) (hT : D.table = some T) (hB : D.leftOffset .B ≠ 0)
    (v k p : Nat) :
    T.endL (List.replicate k (leftBlocks v).reverse).flatten p % GliderKind.A.returns.T = p % GliderKind.A.returns.T ↔
      3 ∣ k := by
  have shape := fun b => D.data_shape hT b
  have hcyc : ∀ b ∈ (List.replicate k (leftBlocks v).reverse).flatten, b.cycle = GliderKind.A.returns.T := by
    intro b hb
    simp only [List.mem_flatten, List.mem_replicate] at hb
    obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hb
    cases b <;> first | rfl | (simp [leftBlocks, List.mem_replicate] at hl)
  have hstep : ∀ b ∈ (List.replicate k (leftBlocks v).reverse).flatten, ∀ p,
      (T.data b).phaseLeft p = (p + D.leftOffset b) % GliderKind.A.returns.T := by
    intro b hb p
    obtain ⟨-, r, hr⟩ := shape b
    rw [(hr p).2, hcyc b hb]
  rw [phase_shift (fun b p => (T.data b).phaseLeft p) D.leftOffset GliderKind.A.returns.T T.endL (fun _ => rfl)
    (fun _ _ _ => rfl) _ hstep p, sum_map_replicate]
  have hs : ((leftBlocks v).reverse.map D.leftOffset).sum = 4 * D.leftOffset .B := by
    have hA : D.leftOffset .A = 0 := rfl
    simp [leftBlocks, hA] <;> omega
  have hlt : D.leftOffset .B < GliderKind.A.returns.T := Nat.mod_lt _ GliderKind.A.returns.pos
  have h3 : GliderKind.A.returns.T = 3 := rfl
  rw [hs, h3]
  rw [h3] at hlt
  have : D.leftOffset .B = 1 ∨ D.leftOffset .B = 2 := by omega
  rcases this with h | h <;> rw [h] <;> omega

end Rule110
