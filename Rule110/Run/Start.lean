import Rule110.Clusters.Carries
import Rule110.Encode.Design

namespace Rule110

theorem blocks_carry_clusters (T : BlockTable) (hT : blockDesign.table = some T) (M : TM) (cfg : TMConfig M)
    (r : InitialRow) (hr : compile T M cfg = some r) :
    CarriesClusters (cyclicOfTM M cfg).appendants (cyclicTapeOfTM M cfg) r :=
  carries_clusters block_seams block_cStart hT _ _ r hr

end Rule110
