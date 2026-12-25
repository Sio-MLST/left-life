import Rule110.Run.Meeting

namespace Rule110

def spreadBound : Int := 8000

def Spread (a b : PlacedGlider) (s : Int) : Prop :=
  ∃ o u, overBetween a b = some o ∧ upBetween 0 a b = some u ∧ 3 * o - 2 * u = s

def SpreadAs (a b c d : PlacedGlider) : Prop := ∃ s, Spread a b s ∧ Spread c d s

def AcceptsTwo (b c md : Block) (acc : List PlacedGlider) : Prop :=
  Collides (fun a => Same a acc) (fun p => Same p (cluster [b, c])) (Across fun a p => Up a p 5)
    (fun _ _ _ _ _ out => ∃ o1 o2 o3 o4 a, out = o1 :: o2 :: o3 :: o4 :: a ∧ MovingData o1 o2 ∧
      MovingData o3 o4 ∧ Up o2 o3 4 ∧ Over o2 o3 3 ∧ Same a acc ∧
      ∃ m1 m2 m3 m4, cluster [.D, md] = [m1, m2, m3, m4] ∧ SpreadAs o1 o2 m1 m2 ∧ SpreadAs o2 o3 m2 m3 ∧
        SpreadAs o3 o4 m3 m4)

def AcceptsGap (acc : List PlacedGlider) : Prop :=
  Collides (fun a => Same a acc) (fun p => Same p (cluster [.J, .I])) (Across fun a p => Up a p 5)
    (fun _ _ _ _ _ out => ∃ o1 o2 o3 o4 a s, out = o1 :: o2 :: o3 :: o4 :: a ∧ MovingData o1 o2 ∧
      MovingData o3 o4 ∧ Up o2 o3 4 ∧ Over o2 o3 3 ∧ Same a acc ∧ Spread o2 o3 s ∧
      -spreadBound ≤ s ∧ s ≤ spreadBound)

theorem acceptor_data :
    ∃ acc : List PlacedGlider,
      (∃ a1 a2 a3, acc = [a1, a2, a3] ∧ a1.kind = .A ∧ a2.kind = .A ∧ a3.kind = .A ∧ Up a1 a2 4 ∧ Up a2 a3 1) ∧
      (∀ b c md, b = .H ∨ b = .I → (c = .I ∧ md = .F) ∨ (c = .J ∧ md = .E) → AcceptsTwo b c md acc) ∧
      AcceptsGap acc := by
  sorry

end Rule110
