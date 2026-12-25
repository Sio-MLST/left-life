import Rule110.Machine.CyclicTag

namespace Rule110

inductive Cluster
  | tapeData (s : Sym)
  | ossifier
  | movingData (s : Sym)
  | invisible
  | rawLeader
  | rawShortLeader
  | preparedLeader
  | preparedShortLeader
  | primaryComponent
  | standardComponent
  | acceptor
  | rejector

end Rule110
