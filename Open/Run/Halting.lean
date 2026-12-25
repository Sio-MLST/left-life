import Rule110.Run.Meeting

namespace Rule110

theorem halt_signal (s : Sym) :
    ∃ os cs : List PlacedGlider, Same os ossifiers ∧ TapeChar s cs ∧
      Free.Joined (os ++ cs) ∧ Free.Apart 0 (os ++ cs) ∧ Clear os cs ∧
      ∃ t j, spatial (evolve t (rowOf (os ++ cs))) j spatialF.length = spatialF := by
  sorry

end Rule110
