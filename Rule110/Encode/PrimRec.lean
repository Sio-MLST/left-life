import Rule110.Claim

namespace Rule110

namespace Data

def ite (c a b : Data) : Data :=
  match c with
  | nil => a
  | cons _ _ => b

def append (xs ys : Data) : Data :=
  recurse (fun p => p) (fun z => cons z.tail.head z.tail.tail.tail) ys xs

def rep (w n : Data) : Data :=
  recurse (fun _ => nil) (fun z => append z.head z.tail.tail.tail) w n

def replaceLast (g xs : Data) : Data :=
  recurse (fun _ => nil)
    (fun z => ite z.tail.tail.head (cons z.head nil) (cons z.tail.head z.tail.tail.tail)) g xs

def nth : Nat → Data → Data
  | 0, x => x.head
  | k + 1, x => nth k x.tail

theorem append_ofList : ∀ as bs : List Data, append (ofList as) (ofList bs) = ofList (as ++ bs)
  | [], _ => rfl
  | a :: as, bs => by
    show cons a (append (ofList as) (ofList bs)) = _
    rw [append_ofList as bs]
    rfl

theorem rep_ofList (w : List Data) :
    ∀ n : Nat, rep (ofList w) (ofNat n) = ofList (List.replicate n w).flatten
  | 0 => rfl
  | n + 1 => by
    show append (ofList w) (rep (ofList w) (ofNat n)) = _
    rw [rep_ofList w n, append_ofList, List.replicate_succ, List.flatten_cons]

theorem ofNat_eq_replicate : ∀ n : Nat, ofNat n = ofList (List.replicate n nil)
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, ofNat, ofNat_eq_replicate n, ofList]

theorem replaceLast_ofList (g : Data) : ∀ xs : List Data,
    replaceLast g (ofList xs) = ofList (xs.dropLast ++ if xs.isEmpty then [] else [g])
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    show cons a (replaceLast g (ofList (b :: l))) = _
    rw [replaceLast_ofList g (b :: l)]
    rfl

theorem nth_ofList : ∀ (k : Nat) (l : List Data), nth k (ofList l) = l.getD k nil
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | k + 1, [] => by
    show nth k (ofList []) = _
    rw [nth_ofList k []]
    rfl
  | k + 1, _ :: l => by
    show nth k (ofList l) = _
    rw [nth_ofList k l]
    rfl

end Data

namespace PrimitiveRecursive

open Data

theorem const : ∀ d : Data, PrimitiveRecursive fun _ => d
  | .nil => .nil
  | .cons a b => .cons (const a) (const b)

theorem rec2 {base step p l : Data → Data} (hb : PrimitiveRecursive base) (hs : PrimitiveRecursive step)
    (hp : PrimitiveRecursive p) (hl : PrimitiveRecursive l) :
    PrimitiveRecursive fun x => Data.recurse base step (p x) (l x) :=
  .comp (.recurse hb hs) (.cons hp hl)

theorem ite {c f g : Data → Data} (hc : PrimitiveRecursive c) (hf : PrimitiveRecursive f)
    (hg : PrimitiveRecursive g) : PrimitiveRecursive fun x => Data.ite (c x) (f x) (g x) := by
  have h := rec2 (step := fun z => g z.head) hf (.comp hg .head) .id hc
  have e : (fun x => Data.ite (c x) (f x) (g x)) = fun x => Data.recurse f (fun z => g z.head) x (c x) := by
    funext x
    cases c x <;> rfl
  rw [e]
  exact h

theorem append {f g : Data → Data} (hf : PrimitiveRecursive f) (hg : PrimitiveRecursive g) :
    PrimitiveRecursive fun x => Data.append (f x) (g x) :=
  rec2 .id (.cons (.comp .head .tail) (.comp .tail (.comp .tail .tail))) hg hf

theorem rep {f g : Data → Data} (hf : PrimitiveRecursive f) (hg : PrimitiveRecursive g) :
    PrimitiveRecursive fun x => Data.rep (f x) (g x) :=
  rec2 .nil (append .head (.comp .tail (.comp .tail .tail))) hf hg

theorem replaceLast {f g : Data → Data} (hf : PrimitiveRecursive f) (hg : PrimitiveRecursive g) :
    PrimitiveRecursive fun x => Data.replaceLast (f x) (g x) :=
  rec2 .nil (ite (.comp .head (.comp .tail .tail)) (.cons .head .nil)
    (.cons (.comp .head .tail) (.comp .tail (.comp .tail .tail)))) hf hg

theorem nth : ∀ (k : Nat) {f : Data → Data}, PrimitiveRecursive f → PrimitiveRecursive fun x => Data.nth k (f x)
  | 0, _, hf => .comp .head hf
  | k + 1, _, hf => nth k (.comp .tail hf)

theorem list : ∀ (fs : List (Data → Data)), (∀ f ∈ fs, PrimitiveRecursive f) →
    PrimitiveRecursive fun x => Data.ofList (fs.map fun f => f x)
  | [], _ => .nil
  | f :: fs, h => .cons (h f List.mem_cons_self) (list fs fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem cases : ∀ (n : Nat) (F : Fin n → Data → Data), (∀ i, PrimitiveRecursive (F i)) →
    ∃ h, PrimitiveRecursive h ∧ ∀ (i : Fin n) (x : Data), h (.cons (ofNat i.val) x) = F i x
  | 0, _, _ => ⟨fun x => x, .id, fun i => i.elim0⟩
  | n + 1, F, hF => by
    obtain ⟨h, hh, e⟩ := cases n (fun i => F i.succ) (fun i => hF i.succ)
    refine ⟨fun y => Data.ite y.head (F 0 y.tail) (h (.cons y.head.tail y.tail)),
      ite .head (.comp (hF 0) .tail) (.comp hh (.cons (.comp .tail .head) .tail)), ?_⟩
    intro i x
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact e i x

theorem table (n : Nat) (F : Fin n → Data) :
    ∃ h, PrimitiveRecursive h ∧ ∀ i : Fin n, h (ofNat i.val) = F i := by
  obtain ⟨h, hh, e⟩ := cases n (fun i _ => F i) (fun i => const (F i))
  exact ⟨fun x => h (.cons x .nil), .comp hh (.cons .id .nil), fun i => e i _⟩

end PrimitiveRecursive

def transduce {m N : Nat} (out : Fin m → Fin N → List Data) (next : Fin m → Fin N → Fin N) :
    List (Fin m) → Fin N → List Data × Fin N
  | [], r => ([], r)
  | a :: as, r =>
    (out a r ++ (transduce out next as (next a r)).1, (transduce out next as (next a r)).2)

namespace Data

def states {N : Nat} (f : Fin N → List Data × Fin N) : Data :=
  ofList ((List.finRange N).map fun r => cons (ofList (f r).1) (ofNat (f r).2.val))

theorem nth_states {N : Nat} (f : Fin N → List Data × Fin N) (r : Fin N) :
    nth r.val (states f) = cons (ofList (f r).1) (ofNat (f r).2.val) := by
  unfold states
  rw [nth_ofList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_finRange]; exact r.isLt)]
  simp

end Data

open Data in
theorem PrimitiveRecursive.walk {m N : Nat} (out : Fin m → Fin N → List Data) (next : Fin m → Fin N → Fin N) :
    ∃ h, PrimitiveRecursive h ∧
      ∀ as : List (Fin m), h (ofList (as.map fun a => ofNat a.val)) = states (transduce out next as) := by
  have one : ∀ a : Fin m, PrimitiveRecursive fun rec_ => ofList ((List.finRange N).map fun r =>
      Data.cons (Data.append (ofList (out a r)) (Data.nth (next a r).val rec_).head) (Data.nth (next a r).val rec_).tail) := by
    intro a
    have h := PrimitiveRecursive.list ((List.finRange N).map fun r rec_ =>
        Data.cons (Data.append (ofList (out a r)) (Data.nth (next a r).val rec_).head) (Data.nth (next a r).val rec_).tail)
      (by
        intro f hf
        obtain ⟨r, -, rfl⟩ := List.mem_map.mp hf
        exact .cons (.append (.const _) (.comp .head (.nth _ .id))) (.comp .tail (.nth _ .id)))
    simp only [List.map_map] at h
    exact h
  obtain ⟨pick, hpick, epick⟩ := PrimitiveRecursive.cases m _ one
  let step : Data → Data := fun z => pick (.cons z.tail.head z.tail.tail.tail)
  have hstep : PrimitiveRecursive step :=
    .comp hpick (.cons (.comp .head .tail) (.comp .tail (.comp .tail .tail)))
  let base : Data → Data := fun _ => states (N := N) fun r => ([], r)
  refine ⟨fun x => Data.recurse base step .nil x,
    PrimitiveRecursive.rec2 (.const _) hstep .nil .id, ?_⟩
  intro as
  induction as with
  | nil => rfl
  | cons a as ih =>
    show pick (.cons (ofNat a.val)
      (Data.recurse base step .nil (ofList (as.map fun a => ofNat a.val)))) = _
    have ih' : Data.recurse base step .nil (ofList (as.map fun a => ofNat a.val)) =
        states (transduce out next as) := ih
    rw [ih', epick]
    unfold states
    congr 1
    refine List.map_congr_left fun r _ => ?_
    have e := Data.nth_states (transduce out next as) (next a r)
    unfold states at e
    rw [e]
    show Data.cons (Data.append (ofList (out a r)) (ofList _)) _ = _
    rw [Data.append_ofList]
    rfl

end Rule110
