import Sharp.LiftExactCount
import Sharp.Interpolate

namespace Sharp.Lift
open Finset
variable {T V : Type} {k d q a : ℕ} {g : V → V → Prop} {S : Finset V}
  {t : List (T × T)}

/-- Spectrum with surjectivity imposed on actual edges. -/
def ExactOf (t : List (T × T)) (g : V → V → Prop) (q : ℕ) :=
  ∃ c : V → V → Fin q, Proper g c ∧ ¬ Rainbow t g c ∧ ∀ a, ∃ x y, g x y ∧ c x y = a

/-- Removing unused names preserves every equality and inequality on edges.
An original edge supplies a default value off the graph. -/
private theorem compress {c : V → V → Fin q} (p : Proper g c) (s : Safe g c)
    (nz : ∃ x y, g x y) (A : Finset (Fin q))
    (ha : ∀ i, i ∈ A ↔ ∃ x y, g x y ∧ c x y = i) :
    Exact g A.card := by
  obtain ⟨u,v,uv⟩ := nz
  have h0 : c u v ∈ A := (ha _).mpr ⟨u,v,uv,rfl⟩
  let num := A.equivFin
  let label (i : Fin q) := if h : i ∈ A then num ⟨i,h⟩ else num ⟨c u v,h0⟩
  have hit (x y) (e : g x y) : c x y ∈ A := (ha _).mpr ⟨x,y,e,rfl⟩
  refine ⟨fun x y => label (c x y),⟨?_,?_⟩,?_,?_⟩
  · exact fun e => congrArg label (p.sym e)
  · intro x y z e f h
    simp only [label,dif_pos (hit x y e),dif_pos (hit x z f)] at h
    exact p.inj e f (congrArg Subtype.val (num.injective h))
  · intro x y z w e f h l xz yw
    exact (s e f h l xz yw).imp (congrArg label) (congrArg label)
  · intro i
    obtain ⟨x,y,h,e⟩ := (ha _).mp (num.symm i).property
    refine ⟨x,y,h,?_⟩
    change label (c x y) = i
    rw [e]
    simp only [label,dif_pos (num.symm i).property,num.apply_symm_apply]

private theorem necessary (ht : Sprout t k) (sg : Simple g)
    (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S)
    (deg : Degree g d) (idx : Index g d) (hd : 1 ≤ d)
    (h : ExactOf t (Tree g S k) q) :
    bound d k ≤ q ∧ ∃ a, a ≤ q ∧ Exact g a ∧ q ≤ a + newEdges S k := by
  classical
  obtain ⟨c,p,hn,used⟩ := h
  let b (x y : V) := c (root k x) (root k y)
  let A := univ.filter (fun i => ∃ x y, g x y ∧ b x y = i)
  have ha (i) : i ∈ A ↔ ∃ x y, g x y ∧ b x y = i := by simp [A]
  have nz : ∃ x y, g x y := by
    obtain ⟨x,F,hF,he⟩ := deg.2
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < F.card by omega)
    exact ⟨x,y,hF y hy⟩
  have pb : Proper g b :=
    ⟨fun e => p.sym (core e),fun e f he => root_inj (p.inj (core e) (core f) he)⟩
  refine ⟨(parameters sp deg idx hd k).2.2 c p,A.card,?_,
    compress pb (retract ht sg sp p hn) nz A ha,?_⟩
  · simpa using card_le_card (subset_univ A)
  let lift (e : Branch V k × Slot k) := c e.1 (kid e.1 e.2)
  have sub : (univ : Finset (Fin q)) ⊆ A ∪ (added S k).image lift := by
    intro i _
    obtain ⟨x,y,e,rfl⟩ := used i
    rcases e with ⟨a,b,rfl,rfl,ab⟩|⟨j,rfl,hx,dx⟩|⟨j,rfl,hy,dy⟩
    · exact mem_union_left _ ((ha _).mpr ⟨a,b,ab,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(x,j),(added_iff x j).mpr ⟨hx,dx⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨(y,j),(added_iff y j).mpr ⟨hy,dy⟩,p.sym (child hy dy j)⟩)
  have hh := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le (f:=lift)) A.card))
  simpa only [card_univ,Fintype.card_fin,added_card] using hh

/-- Tag an added edge by its child. All original edges get the same tag. -/
private noncomputable def tip (x y : Branch V k) : Option (Branch V k) :=
  if depth x < depth y then some y else if depth y < depth x then some x else none

private theorem tip_sym (x y : Branch V k) : tip x y = tip y x := by
  unfold tip
  split_ifs <;> first | rfl | omega

private theorem tip_child (x : Branch V k) (i) : tip x (kid x i) = some (kid x i) := by
  unfold tip
  rw [deeper,if_pos (Nat.lt_succ_self _)]

private theorem sufficient (ht : Sprout t k) (sg : Simple g)
    (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S)
    (dg : AtMost g d) (hd : 1 ≤ d) (hq : bound d k ≤ q)
    (ha : a ≤ q) (h : Exact g a) (hh : q ≤ a + newEdges S k) :
    ExactOf t (Tree g S k) q := by
  classical
  obtain ⟨c,p,s,used⟩ := h
  let b (x y : V) := Fin.castLE ha (c x y)
  have pb : Proper g b :=
    ⟨fun e => congrArg (Fin.castLE ha) (p.sym e),fun e f he => p.inj e f (Fin.castLE_injective ha he)⟩
  obtain ⟨r,pr,hr⟩ := extend pb sp dg hd hq
  let fine (x y : Branch V k) := (r x y,tip x y)
  have pf : Proper (Tree g S k) fine :=
    ⟨fun e => Prod.ext (pr.sym e) (tip_sym _ _),fun e f he => pr.inj e f (congrArg Prod.fst he)⟩
  have sf : Safe (Tree g S k) fine := by
    apply tree_safe sg
    have e : (fun x y => fine (root k x) (root k y)) =
        (fun x y => (b x y,none)) := by
      funext x y
      exact Prod.ext (hr x y) rfl
    rw [e]
    intro x y z w xy yz zw wx xz yw
    exact (s xy yz zw wx xz yw).imp
      (fun eq => Prod.ext (congrArg (Fin.castLE ha) eq) rfl)
      (fun eq => Prod.ext (congrArg (Fin.castLE ha) eq) rfl)
  let old (i : Fin a) : Fin q × Option (Branch V k) := (Fin.castLE ha i,none)
  let fresh (e : Branch V k × Slot k) := fine e.1 (kid e.1 e.2)
  have io : Function.Injective old :=
    fun _ _ he => Fin.castLE_injective ha (congrArg Prod.fst he)
  have sec (e) : (fresh e).2 = some (kid e.1 e.2) := tip_child _ _
  have infresh : Function.Injective fresh := by
    intro u v he
    have eq := Option.some.inj ((sec u).symm.trans ((congrArg Prod.snd he).trans (sec v)))
    exact Prod.ext (kid_inj eq).1 (kid_inj eq).2
  let A := univ.image old
  let B := (added S k).image fresh
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨e,_,he⟩ := mem_image.mp hy
    have bad : some (kid e.1 e.2) = none := (sec e).symm.trans (congrArg Prod.snd he)
    cases bad
  have count : q ≤ (A ∪ B).card := by
    rw [card_union_of_disjoint dis]
    unfold A B
    rw [card_image_of_injective _ io,card_univ,Fintype.card_fin,
      card_image_of_injective _ infresh,added_card]
    exact hh
  have all (v) (hv : v ∈ A ∪ B) :
      ∃ x y, Tree g S k x y ∧ fine x y = v := by
    rcases mem_union.mp hv with hA|hB
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hA
      obtain ⟨x,y,e,hxy⟩ := used i
      exact ⟨_,_,core e,Prod.ext ((hr x y).trans (congrArg (Fin.castLE ha) hxy)) rfl⟩
    · obtain ⟨⟨x,i⟩,he,rfl⟩ := mem_image.mp hB
      obtain ⟨hx,dx⟩ := (added_iff x i).mp he
      exact ⟨_,_,child hx dx i,rfl⟩
  obtain ⟨c',p',s',u'⟩ := interpolate pr pf sf (fun _ _ _ _ _ _ he => congrArg Prod.fst he)
    (tree_finite sp k) ⟨A ∪ B,count,all⟩
  exact ⟨c',p',safe_avoids ht s',u'⟩

/-- The exact spectrum of the lifted target is the union of all intervals
from an original feasible size a to a + newEdges S k, truncated from
below by the ordinary edge chromatic index of the host. -/
theorem exact_lift (ht : Sprout t k) (sg : Simple g)
    (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S)
    (deg : Degree g d) (idx : Index g d) (hd : 1 ≤ d) (q : ℕ) :
    ExactOf t (Tree g S k) q ↔
    bound d k ≤ q ∧ ∃ a, a ≤ q ∧ Exact g a ∧ q ≤ a + newEdges S k := by
  refine ⟨necessary ht sg sp deg idx hd,?_⟩
  rintro ⟨hq,a,ha,h,hh⟩
  exact sufficient ht sg sp deg.1 hd hq ha h hh

end Sharp.Lift
