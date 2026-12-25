import Rule110.Run.Meeting
import Rule110.Encode.Design

namespace Rule110

namespace Clauses

def place (m : Nat) (X : Int) (g : PlacedGlider) : PlacedGlider := Meeting.slide X (advanceN m g)

def placed (m : Nat) (X : Int) (l : List PlacedGlider) : List PlacedGlider := l.map (place m X)

def nextOf (bs : List Block) (c : Block) : List PlacedGlider := (cluster (bs ++ [c])).drop (cluster bs).length

theorem chain_next (c : Block) (hc : BlockDesign.ChainBlock c) :
    ∀ bs : List Block, (∀ b ∈ bs, BlockDesign.ChainBlock b) →
      ∃ R, blockDesign.chain (bs ++ [c]) = blockDesign.chain bs ++ R
  | [], _ => by
    obtain ⟨R, hR⟩ := blockDesign.chain_head block_seams [c] (fun b hb => by
      rw [List.mem_singleton.mp hb]
      exact hc)
    exact ⟨R, hR⟩
  | b :: bs, h => by
    obtain ⟨R, hR⟩ := chain_next c hc bs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨R.map (blockMove b), ?_⟩
    rw [List.cons_append, BlockDesign.chain, BlockDesign.chain, hR, List.map_append, List.append_assoc]

theorem cluster_next (bs : List Block) (c : Block) (hbs : ∀ b ∈ bs, BlockDesign.ChainBlock b)
    (hc : BlockDesign.ChainBlock c) : cluster (bs ++ [c]) = cluster bs ++ nextOf bs c := by
  obtain ⟨R, hR⟩ := chain_next c hc bs hbs
  obtain ⟨S, hS⟩ := blockDesign.chain_head block_seams bs hbs
  have e : cluster (bs ++ [c]) = cluster bs ++ R.map Part.toPlaced := by
    unfold cluster
    rw [hR, hS, List.cons_append, List.tail_cons, List.tail_cons, List.map_append]
  unfold nextOf
  rw [e, List.drop_left]

def Silent (T : Nat) (gs : List PlacedGlider) : Prop :=
  ∀ t, t ≤ T → ∀ j, spatial (evolve t (rowOf gs)) j spatialF.length ≠ spatialF

def LeftFree (eL : Nat → Int) (T : Nat) (g : PlacedGlider) (inp : List PlacedGlider) : Prop :=
  (∀ t, t ≤ T → (advanceN t g).hi + 2 ≤ eL t) ∧ Silent T (g :: inp)

def RightFree (eR : Nat → Int) (T : Nat) (inp q : List PlacedGlider) : Prop :=
  (∀ g, q.head? = some g → ∀ t, t ≤ T → eR t + 2 ≤ (advanceN t g).lo) ∧ Silent T (inp ++ q)

def PairBehind (eL : Nat → Int) (T : Nat) (l r out : List PlacedGlider) : Prop :=
  ∀ g a h, l.head? = some a → out.head? = some h → g.kind = .Ebar → Free.Joined [g, a] →
    g.hi + pairGap ≤ a.lo → (advanceN T g).hi + pairGap ≤ h.lo → LeftFree eL T g (l ++ r)

def PairBehindRej (eL : Nat → Int) (T : Nat) (l r : List PlacedGlider) : Prop :=
  ∀ g a, l.head? = some a → g.kind = .Ebar → Free.Joined [g, a] → g.hi + pairGap ≤ a.lo → LeftFree eL T g (l ++ r)

def OssifierBehind (eL : Nat → Int) (T : Nat) (l r out : List PlacedGlider) : Prop :=
  ∀ g a h, l.head? = some a → out.head? = some h → g.kind = .A4 → Free.Joined [g, a] →
    (advanceN T g).hi + pairGap ≤ a.lo → (advanceN T g).hi + pairGap ≤ h.lo → LeftFree eL T g (l ++ r)

def Handover (L R : List PlacedGlider) (lo hi : Int) (b : Nat → Int) : Prop :=
  lo ≤ b 0 ∧ b 0 < hi ∧ (∀ t, b t - 1 ≤ b (t + 1) ∧ b (t + 1) ≤ b t + 1) ∧
    (∀ t x, b t - 2 ≤ x → x ≤ b t + 3 → evolve t (rowOf L) x = evolve t (rowOf R) x) ∧
    (∀ t x, b t - 14 < x → x ≤ b t →
      spatial (fun y => if y ≤ b t then evolve t (rowOf L) y else evolve t (rowOf R) y) x 14 ≠ spatialF)

def HandsOver (inp a0 next : List PlacedGlider) : Prop :=
  ∃ z h b, inp.getLast? = some z ∧ next.head? = some h ∧ Handover inp (a0 ++ next) z.hi h.lo b

def NextRead (bs : List Block) (c : Block) (m : Nat) (X : Int) (e : PlacedGlider) (v : Int) (T : Nat) : Prop :=
  ∀ h, ((placed m X (nextOf bs c)).map (advanceN T)).head? = some h → ColStep e h v

def NextOver (bs : List Block) (c : Block) (m : Nat) (X : Int) (e : PlacedGlider) (r : Int) (T : Nat) : Prop :=
  ∀ h, ((placed m X (nextOf bs c)).map (advanceN T)).head? = some h → Over e h r

def BlockGColStep (g : Int) : Prop :=
  ∃ a b, (cluster [.G])[0]? = some a ∧ (cluster [.G])[3]? = some b ∧ ColStep a b g

def RawPlace (c : Block) (g : Int) : Prop :=
  ∃ bs h k, bs = (appendantBlocks (List.replicate 6 .Y)).tail ∧ (cluster (bs ++ [c]))[0]? = some h ∧
    (cluster (bs ++ [c]))[(cluster bs).length + 3]? = some k ∧ ColStep h k g

def NextReadRaw (bs : List Block) (c : Block) (m : Nat) (X : Int) (e : PlacedGlider) (v : Int) (T : Nat) : Prop :=
  ∃ k, ((placed m X (nextOf bs c)).map (advanceN T))[3]? = some k ∧ ColStep e k v

def NextAt (C : List PlacedGlider → List PlacedGlider → Prop) (bs : List Block) (c : Block) (m : Nat) (X : Int)
    (_eR : Nat → Int) (inp : List PlacedGlider) (T : Nat) (a : List PlacedGlider) : Prop :=
  C a ((placed m X (nextOf bs c)).map (advanceN T)) ∧
    ∃ a0, a0.map (advanceN T) = a ∧ HandsOver inp a0 (placed m X (nextOf bs c))

def NextMet (bs : List Block) (comps : List Block) (u k l : Int) (m : Nat) (X : Int) (eR : Nat → Int)
    (inp : List PlacedGlider) (T : Nat) (a : List PlacedGlider) : Prop :=
  (∀ c, c ∈ comps → NextAt (Across fun x y => Up x y u) bs c m X eR inp T a) ∧
    ((bs.getLast? = some .I ∨ bs.getLast? = some .J) → NextAt (AtRaw k) bs .K m X eR inp T a) ∧
    ((bs.getLast? = some .I ∨ bs.getLast? = some .J) → NextAt (AtRaw l) bs .L m X eR inp T a)

def NewMet (u : Int) (m : Nat) (X : Int) (eR : Nat → Int) (inp : List PlacedGlider) (T : Nat)
    (out : List PlacedGlider) : Prop :=
  ∃ i1 i2 a, out = i1 :: i2 :: a ∧ NextMet [.G] [.H] u 0 0 m X eR inp T a

def ShortMet (V g : Int) (l r : List PlacedGlider) (eR : Nat → Int) (T : Nat) (out : List PlacedGlider) : Prop :=
  ∃ i1 i2 a m X, out = i1 :: i2 :: a ∧ r.drop 3 = placed m X ((cluster [.L]).drop 3) ∧
    NextAt (AtRaw 0) [.L] .K m X eR (l ++ r) T a ∧ NextReadRaw [.L] .K m X i2 (V + g) T ∧
    NextAt (AtRaw 3) [.L] .L m X eR (l ++ r) T a ∧ NextReadRaw [.L] .L m X i2 (V + g) T

def Behinds (eL : Nat → Int) (T : Nat) (l r out : List PlacedGlider) : Prop :=
  OssifierBehind eL T l r out ∧ PairBehind eL T l r out

def ReadsY (acc : List PlacedGlider) : Prop :=
  Collides (TapeChar .Y) (fun p => Same p (cluster [.G])) (Across fun d p => Over d p 1)
    (fun l r T eL eR out => ∃ m X, r = placed m X (cluster [.G]) ∧ Reading acc 0 l out ∧ AcrossTape r T out ∧
      Behinds eL T l r out ∧ NewMet 5 m X eR (l ++ r) T out ∧
      ∀ i1 i2 a, out = i1 :: i2 :: a → NextOver [.G] .H m X i2 1 T)

def ReadsN (rej : List PlacedGlider) : Prop :=
  Collides (TapeChar .N) (fun p => Same p (cluster [.G])) (Across fun d p => Over d p 1)
    (fun l r T eL eR out => ∃ m X, r = placed m X (cluster [.G]) ∧ Reading rej 4 l out ∧ AcrossTape r T out ∧
      Behinds eL T l r out ∧ NewMet 2 m X eR (l ++ r) T out ∧
      ∀ i1 i2 a, out = i1 :: i2 :: a → NextOver [.G] .H m X i2 1 T)

def ShortReads (s : Sym) (sprep rej : List PlacedGlider) (V g : Int) : Prop :=
  Collides (TapeChar s) (fun p => Same p sprep) (Across fun d p => Over d p 1)
    (fun l r T eL eR out => Reading rej 0 l out ∧ AcrossTape r T out ∧ Behinds eL T l r out ∧
      ShortMet V g l r eR T out)

def Accepts (b : Block) (v V g : Int) (acc : List PlacedGlider) : Prop :=
  Collides (fun a => Same a acc) (fun p => Same p (cluster [b])) (Across fun a p => Up a p 5)
    (fun l r T eL eR out => ∃ a1 o1 o2 a a1' m X, l.head? = some a1 ∧ out = o1 :: o2 :: a ∧ MovingData o1 o2 ∧
      r = placed m X (cluster [b]) ∧ PairBehind eL T l r out ∧
      ((b = .I ∨ b = .J) → NextReadRaw [b] .K m X o2 (V + g) T) ∧ ((b = .I ∨ b = .J) → NextReadRaw [b] .L m X o2 (V + g) T) ∧
      (∃ p1, r.head? = some p1 ∧ OverAt p1 o1 false 2 ∧ -slotBound ≤ 15 * (o1.d - p1.d) - 4 * ((o1.t : Int) - p1.t - T) ∧
        15 * (o1.d - p1.d) - 4 * ((o1.t : Int) - p1.t - T) ≤ slotBound) ∧
      NextOver [b] .I m X o2 1 T ∧ NextOver [b] .J m X o2 1 T ∧
      UpAt a1 0 false o1 T false 0 v ∧ Same a acc ∧ a.head? = some a1' ∧ Up o2 a1' 0 ∧
      NextMet [b] [.I, .J] 5 3 0 m X eR (l ++ r) T a)

def Rejects (b : Block) (v : Int) (rej : List PlacedGlider) : Prop :=
  Collides (fun x => Same x rej) (fun p => Same p (cluster [b])) (Across fun a p => Up a p 2)
    (fun l r T eL eR out => ∃ a a' m X, l.head? = some a ∧ out.head? = some a' ∧ UpAt a 0 false a' T false 0 v ∧
      r = placed m X (cluster [b]) ∧ Same out rej ∧ PairBehindRej eL T l r ∧
      NextMet [b] [.I, .J] 2 0 3 m X eR (l ++ r) T out)

def PreparesK (x : List PlacedGlider) (k : Int) : Prop :=
  Collides (fun a => Same a x) (fun p => Same p (cluster [.K])) (AtRaw k)
    (fun l r T eL _eR out => ∃ m X, r = placed m X (cluster [.K]) ∧ Same out (cluster [.G]) ∧
      PairBehind eL T l r out ∧ out.drop 3 = (r.drop 3).map (advanceN T) ∧ HandsOver (l ++ r) [] (placed m X (nextOf [.K] .H)))

def PreparesL (x : List PlacedGlider) (l g : Int) (sprep : List PlacedGlider) : Prop :=
  Collides (fun a => Same a x) (fun p => Same p (cluster [.L])) (AtRaw l)
    (fun l r T eL _eR out => ∃ m X, r = placed m X (cluster [.L]) ∧ Same out sprep ∧ PairBehind eL T l r out ∧
      (∃ o o3, out[0]? = some o ∧ out[3]? = some o3 ∧ ColStep o o3 g) ∧ out.drop 3 = (r.drop 3).map (advanceN T) ∧
      ∀ c, c = .K ∨ c = .L → HandsOver (l ++ r) [] (placed m X (nextOf [.L] c)))

end Clauses

end Rule110
