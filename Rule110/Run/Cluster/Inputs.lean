import Rule110.Run.Cluster.Margins

namespace Rule110

namespace ReadY

open Check Free Clauses Margins

def p : PlacedGlider := headOf (cluster [.G])

def fits (g : Check.Code) : Bool :=
  let c := Check.glider g
  joinedB [c, p] && overB c p 1 && gapsB 4 (period c p + 1) c p

def prev (o : Int) (c : Check.Code) : Check.Code :=
  ((List.range 200).findSome? fun (k : Nat) => (List.range 7).findSome? fun t =>
    let g : Check.Code := (.C2, t, c.2.2 - (k : Int))
    if joinedB [Check.glider g, Check.glider c] && (overBetween (Check.glider g) (Check.glider c) == some o)
    then some g else none).getD c

found tape : List Check.Code :=
  let d : Check.Code := ((List.range 300).findSome? fun (k : Nat) => (List.range 7).findSome? fun t =>
    let g : Check.Code := (.C2, t, p.d - (k : Int))
    if fits g then some g else none).getD (.C2, 0, 0)
  let c := prev 14 d
  let b := prev 18 c
  let a := prev 18 b
  [a, b, c, d]

def c1 : PlacedGlider := Check.glider (tape.getD 0 (.C2, 0, 0))

def c2 : PlacedGlider := Check.glider (tape.getD 1 (.C2, 0, 0))

def c3 : PlacedGlider := Check.glider (tape.getD 2 (.C2, 0, 0))

def c4 : PlacedGlider := Check.glider (tape.getD 3 (.C2, 0, 0))

def l : List PlacedGlider := [c1, c2, c3, c4]

end ReadY

end Rule110
