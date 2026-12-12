import Sharp.LiftTree

namespace Sharp.Lift
open Finset

variable {V C : Type} {k d q : ℕ} {g : V → V → Prop} {S : Finset V}
  {c : V → V → C} {p : Branch V k → Slot k → C}

/-- The root colour at a non-edge is just a dummy default. -/
private noncomputable def entering (c : V → V → C) (p : Branch V k → Slot k → C)
    (x : Branch V k) : C :=
  List.rec (c x.1 x.1) (fun i l _ => p (x.1,l) i) x.2

noncomputable def ink (c : V → V → C) (p : Branch V k → Slot k → C)
    (x y : Branch V k) : C :=
  if depth x < depth y then entering c p y else
  if depth y < depth x then entering c p x else c x.1 y.1

private theorem up (x : Branch V k) (i) : ink c p x (kid x i) = p x i := by
  unfold ink
  rw [deeper,if_pos (Nat.lt_succ_self _)]
  rfl

private theorem down (x : Branch V k) (i) : ink c p (kid x i) x = p x i := by
  unfold ink
  rw [deeper,if_neg (by omega),if_pos (Nat.lt_succ_self _)]
  rfl

theorem on_root (x y : V) : ink c p (root k x) (root k y) = c x y := rfl

theorem ink_proper (hc : Proper g c) (hi : ∀ x, Function.Injective (p x))
    (hr : ∀ a b i, g a b → c a b ≠ p (root k a) i)
    (hb : ∀ x i j, p x i ≠ p (kid x i) j) :
    Proper (Tree g S k) (ink c p) := by
  constructor
  · rintro x y (⟨a,b,rfl,rfl,e⟩ | ⟨i,rfl,_⟩ | ⟨i,rfl,_⟩)
    · exact hc.sym e
    · rw [up,down]
    · rw [up,down]
  · rintro ⟨a,_|⟨i,l⟩⟩ y z e f he
    · rcases at_root e with ⟨v,rfl,h⟩|⟨j,rfl⟩ <;>
        rcases at_root f with ⟨w,rfl,h'⟩|⟨l,rfl⟩
      · exact congrArg _ (hc.inj h h' he)
      · exact False.elim (hr _ _ _ h (he.trans (up _ _)))
      · exact False.elim (hr _ _ _ h' (he.symm.trans (up _ _)))
      · exact congrArg _ (hi _ ((up _ _).symm.trans (he.trans (up _ _))))
    · let x : Branch V k := (a,l)
      change ink c p (kid x i) y = ink c p (kid x i) z at he
      change Tree g S k (kid x i) y at e
      change Tree g S k (kid x i) z at f
      rcases at_kid e with rfl|⟨j,rfl⟩ <;> rcases at_kid f with rfl|⟨n,rfl⟩
      · rfl
      · rw [down,up] at he
        exact False.elim (hb _ _ _ he)
      · rw [up,down] at he
        exact False.elim (hb _ _ _ he.symm)
      · rw [up,up] at he
        exact congrArg _ (hi _ he)

/-- Fresh tags for all new edges work over an arbitrary original palette. -/
theorem unrestricted (sg : Simple g) (hc : Proper g c) (hs : Safe g c) (S : Finset V) (k) :
    ∃ q : Branch V k → Branch V k → C ⊕ Branch V k,
      Proper (Tree g S k) q ∧ Safe (Tree g S k) q := by
  let b (x y : V) : C ⊕ Branch V k := Sum.inl (c x y)
  let t (x : Branch V k) (i) : C ⊕ Branch V k := Sum.inr (kid x i)
  have hp : Proper g b :=
    ⟨fun h => congrArg Sum.inl (hc.sym h),fun h f he => hc.inj h f (Sum.inl.inj he)⟩
  refine ⟨ink b t,ink_proper hp ?_ ?_ ?_,tree_safe sg ?_⟩
  · exact fun _ _ _ h => (kid_inj (Sum.inr.inj h)).2
  · intro x y i _ h
    cases h
  · intro x i j h
    have e := (kid_inj (Sum.inr.inj h)).1
    have hd := congrArg depth e
    rw [deeper] at hd
    omega
  · intro x y z w a e f h hx hy
    exact (hs a e f h hx hy).imp (congrArg Sum.inl) (congrArg Sum.inl)

noncomputable def bound (d k : ℕ) := d + k + 4

private theorem reserve (A : Finset (Fin q)) (h : A.card + (k+4) ≤ q) :
    ∃ b : Slot k → Fin q, Function.Injective b ∧ ∀ i, b i ∉ A := by
  have hl : Fintype.card (Slot k) ≤ Fintype.card (↥(Aᶜ)) := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin]
    simp only [Slot,Fintype.card_fin]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hl
  exact ⟨fun i => (f i).val,fun _ _ he => f.injective (Subtype.ext he),
    fun i => mem_compl.mp (f i).property⟩

private noncomputable def recurse (r : V → Slot k → Fin q)
    (a : Fin q → Slot k → Fin q) (x : Branch V k) : Slot k → Fin q :=
  List.rec (r x.1) (fun i _ p => a (p i)) x.2

/-- At a root reserve k+4 colours missing at that vertex.
Elsewhere only the colour of the incoming edge is excluded. -/
theorem extend {c : V → V → Fin q} (hp : Proper g c)
    (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S)
    (hd : AtMost g d) (hd1 : 1 ≤ d) (hq : bound d k ≤ q) :
    ∃ b : Branch V k → Branch V k → Fin q, Proper (Tree g S k) b ∧
      ∀ x y, b (root k x) (root k y) = c x y := by
  classical
  unfold bound at hq
  have rr (x : V) : ∃ b : Slot k → Fin q, Function.Injective b ∧
      ∀ i y, g x y → c x y ≠ b i := by
    let B := S.filter (g x)
    let A := B.image (c x)
    have ha : A.card ≤ d :=
      card_image_le.trans (hd x B (fun _ h => (mem_filter.mp h).2))
    obtain ⟨b,hb,he⟩ := reserve (k:=k) A (by omega)
    refine ⟨b,hb,fun i y e eq => he i ?_⟩
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨(sp _ _ e).2,e⟩,eq⟩
  have aa (x : Fin q) : ∃ b : Slot k → Fin q, Function.Injective b ∧ ∀ i, x ≠ b i := by
    obtain ⟨b,hb,he⟩ := reserve (k:=k) {x} (by rw [card_singleton]; omega)
    exact ⟨b,hb,fun i e => he i (mem_singleton.mpr e.symm)⟩
  choose r ri re using rr
  choose a ai ae using aa
  refine ⟨ink c (recurse r a),ink_proper hp ?_ ?_ ?_,on_root⟩
  · rintro ⟨v,_|⟨i,l⟩⟩
    · exact ri v
    · exact ai (recurse r a (v,l) i)
  · exact fun x y i e => re x i y e
  · exact fun x i j => ae (recurse r a x i) j

theorem palette_bound {c : V → V → Fin q} (hp : Proper g c) : AtMost g q := by
  intro v A ha
  have hl := card_le_card_of_injOn (s:=A) (t:=univ) (c v)
    (fun _ _ => mem_univ _) (fun _ hy _ hz h => hp.inj (ha _ hy) (ha _ hz) h)
  simpa using hl

private theorem star (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S) (deg : Degree g d)
    (hd : 1 ≤ d) (k : ℕ) : ∃ x, ∃ A : Finset (Branch V k),
      (∀ y ∈ A, Tree g S k x y) ∧ A.card = bound d k := by
  classical
  obtain ⟨x,A,hA,he⟩ := deg.2
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A.card by omega)
  have hx := (sp _ _ (hA y hy)).1
  let B := A.image (root k)
  let D := univ.image (kid (root k x))
  have hdis : Disjoint B D := by
    apply disjoint_left.mpr
    intro z hz he'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    obtain ⟨i,_,e⟩ := mem_image.mp he'
    simp [kid,root] at e
  refine ⟨root k x,B ∪ D,?_,?_⟩
  · intro z hz
    rcases mem_union.mp hz with hb|hc
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
      exact core (hA _ hv)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hc
      exact child hx (Nat.zero_le _) i
  · rw [card_union_of_disjoint hdis]
    unfold B D bound
    rw [card_image_of_injective _ root_inj,
      card_image_of_injective _ (fun _ _ h => (kid_inj h).2),
      he,card_univ,Fintype.card_fin]
    omega

theorem parameters (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S)
    (deg : Degree g d) (idx : Index g d) (hd : 1 ≤ d) (k : ℕ) :
    Degree (Tree g S k) (bound d k) ∧ Index (Tree g S k) (bound d k) := by
  obtain ⟨c,hc⟩ := idx.1
  have le : d ≤ bound d k := by unfold bound; omega
  have hp : Proper g (fun x y => Fin.castLE le (c x y)) :=
    ⟨fun h => congrArg _ (hc.sym h),fun h f e => hc.inj h f (Fin.castLE_injective le e)⟩
  obtain ⟨b,hb,_⟩ := extend hp sp deg.1 hd (le_refl (bound d k))
  have st := star sp deg hd k
  refine ⟨⟨palette_bound hb,st⟩,⟨⟨b,hb⟩,?_⟩⟩
  obtain ⟨x,A,hA,he⟩ := st
  exact fun _ hp' => he ▸ palette_bound hp' x A hA

end Sharp.Lift
