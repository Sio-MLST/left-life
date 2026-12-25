import Rule110.Run.Journey

namespace Rule110

open Passes A4s Free Check in
theorem journey_cross :
    ∃ P K : Int, ∀ (cs : List PlacedGlider) (e y : PlacedGlider), Spaced cs → cs.head? = some y → e.kind = .Ebar →
      Free.Joined (cs ++ [e]) → Free.Apart 0 (cs ++ [e]) →
      (∀ x, cs.getLast? = some x → Over x e 3 ∧ x.hi + TileC2.sep ≤ e.lo) →
      ∃ (S1 : Nat) (k : Nat → Int),
        4 * (S1 : Int) ≤ 15 * (e.lo - y.lo) + P * (cs.length : Int) + K ∧ Slow k S1 ∧
        y.lo - K ≤ (advanceN S1 (crossed TileC2.b TileC2.Z cs.length e)).lo ∧
        (advanceN S1 (crossed TileC2.b TileC2.Z cs.length e)).hi + 13 + Journey.W ≤ y.lo ∧
        OverAt (crossed TileC2.b TileC2.Z cs.length e) y false 3 ∧
        ∀ (as : List PlacedGlider) (a0 : PlacedGlider), Spaced4 as → (as ++ cs).head? = some a0 →
          Free.Joined (as ++ cs ++ [e]) → Free.Apart 0 (as ++ cs ++ [e]) →
          (∀ x, as.getLast? = some x → (advanceN S1 x).hi + 13 + Journey.W ≤
            (advanceN S1 (crossed TileC2.b TileC2.Z cs.length e)).lo) →
          ∃ eL eR,
            Span S1 eL eR (as ++ cs ++ [e])
              ((as ++ crossed TileC2.b TileC2.Z cs.length e :: cs.map (moved TileC2.a TileC2.Y)).map (advanceN S1)) ∧
            (∀ b0, (as ++ [crossed TileC2.b TileC2.Z cs.length e]).head? = some b0 →
              Box (min a0.lo (advanceN S1 b0).lo - Journey.W) (e.hi + Journey.W) S1 eL eR) ∧
            ∀ t, t ≤ S1 → ∀ i,
              (i < k t → evolve t (rowOf (as ++ cs ++ [e])) i = evolve t (rowOf (as ++ cs)) i) ∧
              (k t + Journey.W ≤ i →
                evolve t (rowOf (as ++ cs ++ [e])) i = evolve t (rowOf (cs.map (moved TileC2.a TileC2.Y))) i) := by
  sorry

open Passes A4s Free Check in
theorem journey_take (as : List PlacedGlider) (a1 e y : PlacedGlider) (S1 : Nat) (sa : Spaced4 (as ++ [a1]))
    (ke : e.kind = .Ebar) (ky : y.kind = .C2) (j : Free.Joined ((as ++ [a1, e]).map (advanceN S1))) (up : Up a1 e 5)
    (near : (advanceN S1 a1).hi + A4s.Take.dist ≤ (advanceN S1 e).lo) (over : OverAt e y false 3)
    (left : (advanceN S1 e).hi + 13 + Journey.W ≤ y.lo) :
    ∃ S eL eR, ∃ c : PlacedGlider, c.kind = .C2 ∧
      Span S eL eR ((as ++ [a1, e]).map (advanceN S1)) ((as ++ [c]).map (advanceN (S + S1))) ∧ OverAt e c true 0 ∧
      (∃ (n m : Nat) (X : Int), advanceN n a1 = Meeting.slide X (advanceN m Ossify.a) ∧
        advanceN n e = Meeting.slide X (advanceN m Ossify.e) ∧
        advanceN (S + S1) c = Meeting.slide X Ossify.c') ∧
      C2Apart c (moved TileC2.a TileC2.Y y) := by
  sorry

end Rule110
