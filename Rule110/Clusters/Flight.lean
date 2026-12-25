import Rule110.Clusters.Placed
import Rule110.Ether.Flight
import Rule110.Encode.Design

namespace Rule110

theorem Part.toPlaced_advance (q : Part) : q.advance.toPlaced = q.toPlaced.advance := by
  by_cases h : q.t + 1 < q.kind.returns.T
  · have a : q.advance = ⟨q.kind, q.t + 1, h, q.off⟩ := dite_eq_left h
    have b : q.toPlaced.advance = ⟨q.kind, q.t + 1, h, q.off⟩ := dite_eq_left h
    rw [a, b]
    rfl
  · have a : q.advance = ⟨q.kind, 0, q.kind.returns.pos, q.off + q.kind.returns.d⟩ := dite_eq_right h
    have b : q.toPlaced.advance = ⟨q.kind, 0, q.kind.returns.pos, q.off + q.kind.returns.d⟩ := dite_eq_right h
    rw [a, b]
    rfl

theorem Part.toPlaced_advanceN (n : Nat) (q : Part) : (q.advanceN n).toPlaced = Rule110.advanceN n q.toPlaced := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    show (q.advance.advanceN n).toPlaced = Rule110.advanceN n q.toPlaced.advance
    rw [ih, Part.toPlaced_advance]

def PartPair (a b : Part) : Prop :=
  (a.right - b.left) % 14 = 0 ∧ ∀ m, Free.Steps [advanceN m a.toPlaced, advanceN m b.toPlaced]

theorem PartPair.advance_both {a b : Part} (h : PartPair a b) (k : Nat) : PartPair (a.advanceN k) (b.advanceN k) := by
  refine ⟨?_, fun m => ?_⟩
  · have x := (Part.advanceN_sides k a).1
    have y := (Part.advanceN_sides k b).2
    have := h.1
    omega
  · have e : ∀ q : Part, Rule110.advanceN m (q.advanceN k).toPlaced = Rule110.advanceN (k + m) q.toPlaced := by
      intro q
      rw [← Part.toPlaced_advanceN, Part.advanceN_add, Part.toPlaced_advanceN]
    rw [e, e]
    exact h.2 _

theorem PartPair.shift {a b : Part} (h : PartPair a b) (x : Int) : PartPair (a.shift x) (b.shift x) := by
  refine ⟨?_, fun m => ?_⟩
  · have ar : (a.shift x).right = a.right - x := Free.moveBy_right x a.toPlaced
    have bl : (b.shift x).left = b.left - x := Free.moveBy_left x b.toPlaced
    have := h.1
    rw [ar, bl]
    omega
  · have e : ∀ q : Part, advanceN m (q.shift x).toPlaced = Free.moveBy x (advanceN m q.toPlaced) :=
      fun q => Free.moveBy_advanceN x m q.toPlaced
    rw [e, e]
    exact Free.steps_moveBy x _ _ (h.2 m)

theorem partPair_of_meets (a b : Part) (ha : ClusterKind a.kind) (hb : ClusterKind b.kind)
    (hj : (a.right - b.left) % 14 = 0) (h : Free.meetsB clusterPeriod a.toPlaced b.toPlaced = true) :
    PartPair a b := by
  refine ⟨hj, fun m => ?_⟩
  have hr : m % clusterPeriod < clusterPeriod := Nat.mod_lt _ GliderKind.Ebar.returns.pos
  have e : ∀ q : Part, ClusterKind q.kind → advanceN m q.toPlaced =
      Free.moveBy (GliderKind.Ebar.returns.d * ((m / clusterPeriod : Nat) : Int))
        (advanceN (m % clusterPeriod) q.toPlaced) := by
    intro q hq
    have c := Part.advanceN_cycles q hq (m % clusterPeriod) (m / clusterPeriod)
    rw [Nat.mod_add_div] at c
    rw [← Part.toPlaced_advanceN, ← Part.toPlaced_advanceN, c]
    rfl
  rw [e a ha, e b hb]
  refine Free.steps_moveBy _ _ _ (Free.meet_steps _ _ ?_ (Free.meets_spec _ _ _ h _ hr))
  exact Free.pair_phase _ _ _ hj

def PartsFly : List Part → Prop
  | a :: b :: rest => PartPair a b ∧ PartsFly (b :: rest)
  | _ => True

theorem partsFly_append (m : Part) (B : List Part) :
    ∀ A : List Part, PartsFly (A ++ [m]) → PartsFly (m :: B) → PartsFly (A ++ m :: B)
  | [], _, h2 => h2
  | [_], h1, h2 => ⟨h1.1, h2⟩
  | _ :: a' :: A, h1, h2 => ⟨h1.1, partsFly_append m B (a' :: A) h1.2 h2⟩

theorem partsFly_of_pairs : ∀ l : List Part, (∀ g ∈ l.zip l.tail, PartPair g.1 g.2) → PartsFly l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h =>
    ⟨h (a, b) List.mem_cons_self,
      partsFly_of_pairs (b :: rest) (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

theorem partsFly_advance (n : Nat) : ∀ l : List Part, PartsFly l → PartsFly (l.map (Part.advanceN n))
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: rest, h => ⟨h.1.advance_both n, partsFly_advance n (b :: rest) h.2⟩

theorem partsFly_shift (x : Int) : ∀ l : List Part, PartsFly l → PartsFly (l.map (Part.shift x))
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: rest, h => ⟨h.1.shift x, partsFly_shift x (b :: rest) h.2⟩

theorem partsFly_move (b : Block) (l : List Part) (h : PartsFly l) : PartsFly (l.map (blockMove b)) := by
  have e : l.map (blockMove b) = (l.map (Part.advanceN (blockOffset b))).map (Part.shift (blockShift b)) := by
    rw [List.map_map]; rfl
  rw [e]
  exact partsFly_shift _ _ (partsFly_advance _ _ h)

def blockMeetsB (l : List Part) : Bool :=
  (l.zip l.tail).all fun g => Free.meetsB clusterPeriod g.1.toPlaced g.2.toPlaced

theorem block_block_meets (b : Block) (hb : BlockDesign.ChainBlock b) : blockMeetsB (blockDesign.gliders b) = true := by
  obtain ⟨hA, hB, hC⟩ := hb
  cases b with
  | A => exact absurd rfl hA
  | B => exact absurd rfl hB
  | C => exact absurd rfl hC
  | D => decide +kernel
  | E => decide +kernel
  | F => decide +kernel
  | G => decide +kernel
  | H => decide +kernel
  | I => decide +kernel
  | J => decide +kernel
  | K => decide +kernel
  | L => decide +kernel

theorem block_block_flies (b : Block) (hb : BlockDesign.ChainBlock b) : PartsFly (blockDesign.gliders b) := by
  have hf := block_seams b hb
  have h := block_block_meets b hb
  unfold blockMeetsB at h
  rw [List.all_eq_true] at h
  apply partsFly_of_pairs
  intro g hg
  have ha := (List.of_mem_zip (a := g.1) (b := g.2) hg).1
  have hb' := List.mem_of_mem_tail (List.of_mem_zip (a := g.1) (b := g.2) hg).2
  refine partPair_of_meets _ _ (hf.kinds _ ha) (hf.kinds _ hb') ?_ (h g hg)
  have fit := hf.fit
  unfold blockFitB at fit
  rw [List.all_eq_true] at fit
  have m := fit g hg
  simp only [Bool.and_eq_true, beq_iff_eq] at m
  exact m.1

theorem block_chain_flies :
    ∀ bs : List Block, (∀ b ∈ bs, BlockDesign.ChainBlock b) → PartsFly (blockDesign.chain bs)
  | [], _ => trivial
  | b :: bs, hbs => by
    have hb := hbs b List.mem_cons_self
    have hbs' : ∀ x ∈ bs, BlockDesign.ChainBlock x := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    obtain ⟨es, -⟩ := blockDesign.gliders_split b (block_seams b hb)
    obtain ⟨R, hR⟩ := blockDesign.chain_head block_seams bs hbs'
    have e2 : (blockDesign.chain bs).map (blockMove b) = blockMove b blockSeam :: R.map (blockMove b) := by
      rw [hR, List.map_cons]
    have left := block_block_flies b hb
    rw [es] at left
    have right := partsFly_move b _ (block_chain_flies bs hbs')
    rw [e2] at right
    rw [BlockDesign.chain, e2]
    exact partsFly_append _ _ _ left right

theorem block_chain_C_flies (bs : List Block) (hbs : ∀ b ∈ bs, BlockDesign.ChainBlock b) :
    PartsFly (blockDesign.chain (.C :: bs)) := by
  have hd : (blockDesign.gliders .C).dropLast = [] := by rw [block_cStart]; rfl
  rw [BlockDesign.chain, hd, List.nil_append]
  exact partsFly_move _ _ (block_chain_flies bs hbs)

theorem wide_Ebar : Free.wideB .Ebar = true := by decide +kernel

def PartTrip (a c : Part) : Prop := ∀ m, Free.Sep (advanceN m a.toPlaced) (advanceN m c.toPlaced)

theorem PartTrip.advance_both {a c : Part} (h : PartTrip a c) (k : Nat) : PartTrip (a.advanceN k) (c.advanceN k) := by
  intro m
  have e : ∀ q : Part, advanceN m (q.advanceN k).toPlaced = advanceN (k + m) q.toPlaced := by
    intro q
    rw [← Part.toPlaced_advanceN, Part.advanceN_add, Part.toPlaced_advanceN]
  rw [e, e]
  exact h _

theorem sep_moveBy (x : Int) (a c : PlacedGlider) (h : Free.Sep a c) : Free.Sep (Free.moveBy x a) (Free.moveBy x c) := by
  unfold Free.Sep at h ⊢
  simp only [Free.moveBy_advance, Free.moveBy_hi, Free.moveBy_lo]
  omega

theorem PartTrip.shift {a c : Part} (h : PartTrip a c) (x : Int) : PartTrip (a.shift x) (c.shift x) := by
  intro m
  have e : ∀ q : Part, advanceN m (q.shift x).toPlaced = Free.moveBy x (advanceN m q.toPlaced) :=
    fun q => Free.moveBy_advanceN x m q.toPlaced
  rw [e, e]
  exact sep_moveBy x _ _ (h m)

def sepsB : Nat → PlacedGlider → PlacedGlider → Bool
  | 0, _, _ => true
  | n + 1, a, c => decide (Free.Sep a c) && sepsB n a.advance c.advance

theorem seps_spec : ∀ (n : Nat) (a c : PlacedGlider), sepsB n a c = true →
    ∀ r, r < n → Free.Sep (advanceN r a) (advanceN r c)
  | 0, _, _, _, r, hr => absurd hr (Nat.not_lt_zero r)
  | n + 1, a, c, h, r, hr => by
    simp only [sepsB, Bool.and_eq_true, decide_eq_true_eq] at h
    cases r with
    | zero => exact h.1
    | succ r => exact seps_spec n a.advance c.advance h.2 r (by omega)

theorem partTrip_of_seps (a c : Part) (ha : ClusterKind a.kind) (hc : ClusterKind c.kind)
    (h : sepsB clusterPeriod a.toPlaced c.toPlaced = true) : PartTrip a c := by
  intro m
  have hr : m % clusterPeriod < clusterPeriod := Nat.mod_lt _ GliderKind.Ebar.returns.pos
  have e : ∀ q : Part, ClusterKind q.kind → advanceN m q.toPlaced =
      Free.moveBy (GliderKind.Ebar.returns.d * ((m / clusterPeriod : Nat) : Int))
        (advanceN (m % clusterPeriod) q.toPlaced) := by
    intro q hq
    have x := Part.advanceN_cycles q hq (m % clusterPeriod) (m / clusterPeriod)
    rw [Nat.mod_add_div] at x
    rw [← Part.toPlaced_advanceN, ← Part.toPlaced_advanceN, x]
    rfl
  rw [e a ha, e c hc]
  exact sep_moveBy _ _ _ (seps_spec _ _ _ h _ hr)

theorem partTrip_of_wide (a b c : Part) (hab : PartPair a b) (hbc : PartPair b c) (k : Free.wideB b.kind = true) :
    PartTrip a c := by
  intro m
  have x := (hab.2 m).1
  have y := (hbc.2 m).1
  have kb : (advanceN m b.toPlaced).kind = b.kind := (Free.advanceN_spec m b.toPlaced).1
  exact Free.sep_of_wide _ (advanceN m b.toPlaced) _ x.1 x.2.1 y.1 y.2.1 (by rw [kb]; exact k)

def PartsSep : List Part → Prop
  | a :: b :: c :: rest => PartTrip a c ∧ PartsSep (b :: c :: rest)
  | _ => True

theorem partsSep_advance (n : Nat) : ∀ l : List Part, PartsSep l → PartsSep (l.map (Part.advanceN n))
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | _ :: b :: c :: rest, h => ⟨h.1.advance_both n, partsSep_advance n (b :: c :: rest) h.2⟩

theorem partsSep_shift (x : Int) : ∀ l : List Part, PartsSep l → PartsSep (l.map (Part.shift x))
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | _ :: b :: c :: rest, h => ⟨h.1.shift x, partsSep_shift x (b :: c :: rest) h.2⟩

theorem partsSep_move (b : Block) (l : List Part) (h : PartsSep l) : PartsSep (l.map (blockMove b)) := by
  have e : l.map (blockMove b) = (l.map (Part.advanceN (blockOffset b))).map (Part.shift (blockShift b)) := by
    rw [List.map_map]; rfl
  rw [e]
  exact partsSep_shift _ _ (partsSep_advance _ _ h)

theorem partsSep_append (m : Part) (B : List Part) (k : Free.wideB m.kind = true) (hB : PartsFly (m :: B))
    (sB : PartsSep (m :: B)) :
    ∀ A : List Part, PartsFly (A ++ [m]) → PartsSep (A ++ [m]) → PartsSep (A ++ m :: B)
  | [], _, _ => sB
  | [a], h, _ => by
    cases B with
    | nil => trivial
    | cons c cs => exact ⟨partTrip_of_wide a m c h.1 hB.1 k, sB⟩
  | [_, a'], h, s => ⟨s.1, partsSep_append m B k hB sB [a'] h.2 s.2⟩
  | _ :: a' :: a'' :: A, h, s => ⟨s.1, partsSep_append m B k hB sB (a' :: a'' :: A) h.2 s.2⟩

def tripsB : List Part → Bool
  | a :: b :: c :: rest =>
    (b.kind == .Ebar || sepsB clusterPeriod a.toPlaced c.toPlaced) && tripsB (b :: c :: rest)
  | _ => true

theorem partsSep_of_trips : ∀ l : List Part, PartsFly l → (∀ g ∈ l, ClusterKind g.kind) → tripsB l = true →
    PartsSep l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | [_, _], _, _, _ => trivial
  | a :: b :: c :: rest, f, k, h => by
    simp only [tripsB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    refine ⟨?_, partsSep_of_trips (b :: c :: rest) f.2 (fun g hg => k g (List.mem_cons_of_mem _ hg)) h.2⟩
    rcases h.1 with e | e
    · exact partTrip_of_wide a b c f.1 f.2.1 (by rw [e]; exact wide_Ebar)
    · exact partTrip_of_seps a c (k a List.mem_cons_self)
        (k c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) e

theorem block_block_trips (b : Block) (hb : BlockDesign.ChainBlock b) : tripsB (blockDesign.gliders b) = true := by
  obtain ⟨hA, hB, hC⟩ := hb
  cases b with
  | A => exact absurd rfl hA
  | B => exact absurd rfl hB
  | C => exact absurd rfl hC
  | D => decide +kernel
  | E => decide +kernel
  | F => decide +kernel
  | G => decide +kernel
  | H => decide +kernel
  | I => decide +kernel
  | J => decide +kernel
  | K => decide +kernel
  | L => decide +kernel

theorem block_chain_sep :
    ∀ bs : List Block, (∀ b ∈ bs, BlockDesign.ChainBlock b) → PartsSep (blockDesign.chain bs)
  | [], _ => trivial
  | b :: bs, hbs => by
    have hb := hbs b List.mem_cons_self
    have hbs' : ∀ x ∈ bs, BlockDesign.ChainBlock x := fun x hx => hbs x (List.mem_cons_of_mem _ hx)
    obtain ⟨es, -⟩ := blockDesign.gliders_split b (block_seams b hb)
    obtain ⟨R, hR⟩ := blockDesign.chain_head block_seams bs hbs'
    have e2 : (blockDesign.chain bs).map (blockMove b) = blockMove b blockSeam :: R.map (blockMove b) := by
      rw [hR, List.map_cons]
    have fl := block_block_flies b hb
    have sl := partsSep_of_trips _ fl (block_seams b hb).kinds (block_block_trips b hb)
    rw [es] at fl sl
    have fr := partsFly_move b _ (block_chain_flies bs hbs')
    have sr := partsSep_move b _ (block_chain_sep bs hbs')
    rw [e2] at fr sr
    have km : Free.wideB (blockMove b blockSeam).kind = true := by
      show Free.wideB (blockSeam.advanceN (blockOffset b)).kind = true
      rw [(Part.advanceN_spec _ blockSeam).1]
      exact wide_Ebar
    rw [BlockDesign.chain, e2]
    exact partsSep_append _ _ km fr sr _ fl sl

theorem block_chain_C_sep (bs : List Block) (hbs : ∀ b ∈ bs, BlockDesign.ChainBlock b) :
    PartsSep (blockDesign.chain (.C :: bs)) := by
  have hd : (blockDesign.gliders .C).dropLast = [] := by rw [block_cStart]; rfl
  rw [BlockDesign.chain, hd, List.nil_append]
  exact partsSep_move _ _ (block_chain_sep bs hbs)

theorem joined_of_partsFly : ∀ l : List Part, PartsFly l → Free.Joined (l.map Part.toPlaced)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: rest, h => ⟨h.1.1, joined_of_partsFly (b :: rest) h.2⟩

theorem always_of_partsFly : ∀ l : List Part, PartsFly l → Free.Always (l.map Part.toPlaced)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: rest, h => ⟨h.1.2, always_of_partsFly (b :: rest) h.2⟩

theorem seps_of_partsSep (m : Nat) : ∀ l : List Part, PartsSep l → Free.Seps ((l.map Part.toPlaced).map (advanceN m))
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | _ :: b :: c :: rest, h => ⟨h.1 m, seps_of_partsSep m (b :: c :: rest) h.2⟩

theorem flies_of_parts (l : List Part) (h : PartsFly l) (s : PartsSep l) : Free.Flies (l.map Part.toPlaced) := by
  have hj := joined_of_partsFly l h
  have ha := always_of_partsFly l h
  have hs := fun m => seps_of_partsSep m l s
  generalize l.map Part.toPlaced = gs at hj ha hs ⊢
  cases gs with
  | nil => trivial
  | cons a rest => exact Free.flies_of_always a rest hj ha hs

theorem block_right_flies (bs : List Block) (hbs : ∀ b ∈ bs, BlockDesign.ChainBlock b) (n : Nat) :
    Free.Flies (((blockDesign.chain bs).map (Part.advanceN n)).map Part.toPlaced) :=
  flies_of_parts _ (partsFly_advance n _ (block_chain_flies bs hbs)) (partsSep_advance n _ (block_chain_sep bs hbs))

theorem block_right_C_flies (bs : List Block) (hbs : ∀ b ∈ bs, BlockDesign.ChainBlock b) (n : Nat) :
    Free.Flies (((blockDesign.chain (.C :: bs)).map (Part.advanceN n)).map Part.toPlaced) :=
  flies_of_parts _ (partsFly_advance n _ (block_chain_C_flies bs hbs))
    (partsSep_advance n _ (block_chain_C_sep bs hbs))

end Rule110
