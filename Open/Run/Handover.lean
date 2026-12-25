import Rule110.Run.Cluster.Accepts

namespace Rule110

theorem acceptor_hands_I :
    ∃ a0, a0.map (advanceN AcceptsI.run.T) = AcceptsI.a ∧
      Clauses.HandsOver AcceptsI.inp a0 (Clauses.placed 0 0 (Clauses.nextOf [.I] .I)) := by
  sorry

end Rule110
