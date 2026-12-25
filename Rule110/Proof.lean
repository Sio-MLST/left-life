import Rule110.Claim
import Rule110.Machine.Embed
import Rule110.Machine.TmToTag
import Rule110.Encode.Computable
import Open.Simulation

namespace Rule110

theorem rule110_weakly_universal : Rule110WeaklyUniversal := by
  obtain ⟨_, T, N, _, hT, h⟩ := cyclic_tag_in_rule110
  refine ⟨spatialF, fun M => ?_⟩
  obtain ⟨encode, hencode, hrow⟩ := compile_primitive_recursive T N hT M fun input => by
    obtain ⟨r, hr, _⟩ := h M.toTM (M.toConfig input)
    simp [hr]
  refine ⟨encode, hencode, fun input => ?_⟩
  obtain ⟨r, hr, hf⟩ := h M.toTM (M.toConfig input)
  exact ⟨r, hrow input r hr, ((M.halts_iff input).trans (tm_to_cyclic M.toTM (M.toConfig input))).trans hf⟩

end Rule110
