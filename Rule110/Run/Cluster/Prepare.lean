import Rule110.Run.Cluster.Handover

namespace Rule110

namespace Prep

open Check Free Clauses Margins Hand

def edgesGo (inp : List PlacedGlider) (f : Frame) : Nat → Nat → Nat → List (Int × Int) → List (Int × Int)
  | 0, _, _, es => es
  | k + 1, t, w, es => edgesGo inp f k (t + 1) (bitStep f.N w) (rawEdges inp f t w :: es)

def known (inp out : List PlacedGlider) (T : Nat) : Check.Data :=
  let f := Check.frame inp T
  ⟨T, envelope (edgesGo inp f (T + 1) 0 (Check.start inp f) []).reverse, out.map code⟩

def shape : List PlacedGlider := cluster [.G]

def anchor : PlacedGlider := shape.getD 3 (Check.glider (.Ebar, 0, 0))

def phase (T : Nat) (next : List PlacedGlider) : Nat :=
  ((advanceN T (next.getD 3 anchor)).t + 30 - anchor.t) % 30

def column (T : Nat) (next : List PlacedGlider) : Int :=
  (advanceN T (next.getD 3 anchor)).d - (advanceN (phase T next) anchor).d

def prepared (T : Nat) (next : List PlacedGlider) : List PlacedGlider := placed (phase T next) (column T next) shape

def followWith (cand : Nat → List PlacedGlider) (T : Nat) (z : PlacedGlider) (next : List PlacedGlider) : Check.Data :=
  let inp := back T z :: next
  (([300, 600, 900, 1200, 1500, 1800].map fun S => known inp (cand S) S).find? (meetingB inp)).getD ⟨0, [], []⟩

theorem prepared_tail : ((prepared 0 (cluster [.K])).drop 2).map (fun g => (g.kind, g.t, g.d)) =
    ((cluster [.K]).drop 2).map (fun g => (g.kind, g.t, g.d)) := by
  decide +kernel

def followLong (T : Nat) (z : PlacedGlider) (next : List PlacedGlider) : Check.Data :=
  followWith (fun S => prepared S next) T z next

def preparedShort (T : Nat) (next : List PlacedGlider) : List PlacedGlider :=
  (prepared (T + 21) next).take 2 ++ (next.drop 2).map (advanceN T)

def followShort (T : Nat) (z : PlacedGlider) (next : List PlacedGlider) : Check.Data :=
  followWith (fun S => preparedShort S next) T z next

def pairsB : List PlacedGlider → Bool
  | a :: b :: rest => meetsB 30 a b && pairsB (b :: rest)
  | _ => true

def triplesB : List PlacedGlider → Bool
  | a :: b :: c :: rest =>
    (List.range 30).all (fun r => decide (Free.Sep (advanceN r a) (advanceN r c))) && triplesB (b :: c :: rest)
  | _ => true

def flightB (l : List PlacedGlider) : Bool :=
  joinedB l && l.all keptB && pairsB l && triplesB l

theorem turns (g : PlacedGlider) (h : keptB g = true) (r : Nat) :
    ∀ q, advanceN (30 * q + r) g = Meeting.slide (-8 * (q : Int)) (advanceN r g)
  | 0 => by
    rw [show 30 * 0 + r = r by omega]
    exact Meeting.glider_ext _ _ rfl rfl (show (advanceN r g).d = (advanceN r g).d + -8 * ((0 : Nat) : Int) by omega)
  | q + 1 => by
    rw [show 30 * (q + 1) + r = (30 * q + r) + 30 by omega, kept_period g h, turns g h r q]
    exact Meeting.glider_ext _ _ rfl rfl
      (show (advanceN r g).d + -8 * (q : Int) + -8 = (advanceN r g).d + -8 * ((q + 1 : Nat) : Int) by omega)

theorem pair_steps (a b : PlacedGlider) (ka : keptB a = true) (kb : keptB b = true)
    (j : (a.rightPhase - b.leftPhase) % 14 = 0) (h : meetsB 30 a b = true) (m : Nat) :
    Free.Steps [advanceN m a, advanceN m b] := by
  have x := turns a ka (m % 30) (m / 30)
  have y := turns b kb (m % 30) (m / 30)
  rw [show 30 * (m / 30) + m % 30 = m by omega] at x y
  rw [x, y]
  exact Free.steps_moveBy _ _ _ (Free.meet_steps _ _ (Free.pair_phase _ _ _ j)
    (Free.meets_spec _ _ _ h _ (Nat.mod_lt _ (by omega))))

theorem always_of : ∀ l : List PlacedGlider, Free.Joined l → (∀ g, g ∈ l → keptB g = true) → pairsB l = true →
    Free.Always l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | a :: b :: rest, j, k, p => by
    simp only [pairsB, Bool.and_eq_true] at p
    exact ⟨pair_steps a b (k a (by simp)) (k b (by simp)) j.1 p.1,
      always_of (b :: rest) j.2 (fun g hg => k g (List.mem_cons_of_mem _ hg)) p.2⟩

theorem seps_of : ∀ l : List PlacedGlider, (∀ g, g ∈ l → keptB g = true) → triplesB l = true →
    ∀ m, Free.Seps (l.map (advanceN m))
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | [_, _], _, _, _ => trivial
  | a :: b :: c :: rest, k, h, m => by
    simp only [triplesB, Bool.and_eq_true] at h
    refine ⟨?_, seps_of (b :: c :: rest) (fun g hg => k g (List.mem_cons_of_mem _ hg)) h.2 m⟩
    have x := turns a (k a (by simp)) (m % 30) (m / 30)
    have y := turns c (k c (by simp)) (m % 30) (m / 30)
    rw [show 30 * (m / 30) + m % 30 = m by omega] at x y
    rw [x, y]
    exact sep_moveBy _ _ _ (of_decide_eq_true (List.all_eq_true.mp h.1 _ (List.mem_range.mpr (Nat.mod_lt _ (by omega)))))

theorem apart_of : ∀ l : List PlacedGlider, Free.Always l → ∀ m, Free.Apart 0 (l.map (advanceN m))
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, h, m => by
    have x := (h.1 m).1.1
    exact ⟨by omega, apart_of (b :: rest) h.2 m⟩

theorem flight (l : List PlacedGlider) (ne : l ≠ []) (h : flightB l = true) :
    Free.Flies l ∧ ∀ n, Free.Apart 0 (l.map (advanceN n)) := by
  unfold flightB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨j, k⟩, p⟩, w⟩ := h
  have al := always_of l (joined_spec _ j) (List.all_eq_true.mp k) p
  refine ⟨?_, apart_of l al⟩
  cases l with
  | nil => exact absurd rfl ne
  | cons a rest => exact Free.flies_of_always _ _ (joined_spec _ j) al (seps_of _ (List.all_eq_true.mp k) w)

def handB (inp next : List PlacedGlider) (T : Nat) (z : PlacedGlider) (d : Check.Data) : Bool :=
  let a0 := back T z
  meetingB (a0 :: next) d && flightB (d.out.map Check.glider) && decide ((advanceN T a0).kind = z.kind) &&
    decide ((advanceN T a0).t = z.t) && decide ((advanceN T a0).d = z.d) &&
    meetsOk inp (a0 :: next) [z] (d.out.map Check.glider) next T d.T (window T d) (cut inp)

theorem hands_checked {T : Nat} {eL eR : Nat → Int} {inp next : List PlacedGlider} {z : PlacedGlider}
    (m : Meeting T eL eR inp [z]) (d : Check.Data) (ok : handB inp next T z d = true) :
    ∃ l, l.map (advanceN T) = [z] ∧ Clauses.HandsOver inp l next := by
  unfold handB at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨run, fly⟩, k⟩, t⟩, at'⟩, rest⟩ := ok
  have ne : d.out.map Check.glider ≠ [] := by
    intro e
    unfold meetingB at run
    simp only [e, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_and] at run
    exact Bool.noConfusion run
  have fl := flight _ ne fly
  have m' : Meeting d.T (edgeL d) (edgeR d) ([back T z] ++ next) (d.out.map Check.glider) :=
    meeting_sound _ _ run fl.1 fl.2
  have moved : advanceN T (back T z) = z := Meeting.glider_ext _ _ k t at'
  exact ⟨[back T z], by rw [List.map_cons, List.map_nil, moved], hands_meet m m' _ _ rest⟩

end Prep

end Rule110
