import Rule110.Claim
import Rule110.Machine.TmToTag
import Rule110.Encode.Design

namespace Rule110

theorem halts_iff_signal (T : BlockTable) (hT : blockDesign.table = some T) (M : TM) (cfg : TMConfig M)
    (r : InitialRow) (hr : compile T M cfg = some r) :
    (cyclicOfTM M cfg).Exhausts (cyclicTapeOfTM M cfg) ↔ Shows spatialF r := by
  sorry

theorem cyclic_tag_in_rule110 : ∃ (D : BlockDesign) (T : BlockTable) (N : Nat),
    D.table = some T ∧ T.FiniteState N ∧
    ∀ (M : TM) (cfg : TMConfig M), ∃ r, compile T M cfg = some r ∧
      ((cyclicOfTM M cfg).Exhausts (cyclicTapeOfTM M cfg) ↔ Shows spatialF r) := by
  obtain ⟨T, N, hT⟩ := block_design_exists
  refine ⟨blockDesign, T, N, hT.table, hT.finite, fun M cfg => ?_⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (compile_total blockDesign T N hT M cfg)
  exact ⟨r, hr, halts_iff_signal T hT.table M cfg r hr⟩

end Rule110
