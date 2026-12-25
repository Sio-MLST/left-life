import Rule110.Claim
import Rule110.Rule.Table

namespace Rule110

def bits (s : String) : List Bool := s.toList.map (fun c => c == '1')

def spatialF : List Bool := bits "01101001101000"

def DetectsF (r : InitialRow) : Prop :=
  ∃ t j, spatial (evolve t r.toRow) j spatialF.length = spatialF

def temporal (x : Row) (t₀ : Nat) (j : Int) (n : Nat) : List Bool :=
  (List.range n).map (fun k => evolve (t₀ + k) x j)

def temporalF : List Bool := bits "110101010111111"

def DetectsFTemporal (r : InitialRow) : Prop :=
  ∃ t₀ j, temporal r.toRow t₀ j temporalF.length = temporalF

end Rule110
