import Sharp.Lift
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Sharp.Lift
open Finset

variable {V : Type} {k : ℕ} {S : Finset V}

/-- All rooted words of length at most m over k+4 symbols. -/
noncomputable def words (S : Finset V) (k : ℕ) : ℕ → Finset (Branch V k) := by
  classical
  exact Nat.rec (S.image (root k)) (fun _ F =>
    S.image (root k) ∪ (F ×ˢ univ).image (fun p => kid p.1 p.2))

theorem word_iff (x : Branch V k) (m : ℕ) :
    x ∈ words S k m ↔ x.1 ∈ S ∧ depth x ≤ m := by
  classical
  induction m generalizing x with
  | zero =>
    change x ∈ S.image (root k) ↔ _
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact ⟨ha,le_rfl⟩
    · rintro ⟨hx,hd⟩
      have h := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
      exact mem_image.mpr ⟨x.1,hx,Prod.ext rfl h.symm⟩
  | succ m ih =>
    change x ∈ S.image (root k) ∪
      ((words S k m) ×ˢ univ).image (fun p => kid p.1 p.2) ↔ _
    constructor
    · intro h
      rcases mem_union.mp h with a|b
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp a
        exact ⟨hv,Nat.zero_le _⟩
      · obtain ⟨⟨v,i⟩,hv,rfl⟩ := mem_image.mp b
        obtain ⟨ha,hd⟩ := (ih v).mp (mem_product.mp hv).1
        exact ⟨ha,Nat.succ_le_succ hd⟩
    · rcases x with ⟨a,_|⟨i,l⟩⟩ <;> rintro ⟨ha,hd⟩
      · exact mem_union_left _ (mem_image.mpr ⟨a,ha,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨((a,l),i),
          mem_product.mpr ⟨(ih _).mpr ⟨ha,Nat.le_of_succ_le_succ hd⟩,mem_univ _⟩,rfl⟩)

theorem words_card (S : Finset V) (k m : ℕ) :
    (words S k m).card = S.card * ∑ i ∈ range (m+1), (k+4)^i := by
  classical
  induction m with
  | zero =>
    change (S.image (root k)).card = _
    rw [card_image_of_injective _ root_inj]
    simp
  | succ m ih =>
    let A := S.image (root k)
    let B := ((words S k m) ×ˢ univ).image (fun p => kid p.1 p.2)
    have dis : Disjoint A B := by
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      obtain ⟨p,_,e⟩ := mem_image.mp hy
      simp [root,kid] at e
    have inj : Function.Injective (fun p : Branch V k × Slot k => kid p.1 p.2) :=
      fun _ _ e => Prod.ext (kid_inj e).1 (kid_inj e).2
    change (A ∪ B).card = _
    rw [card_union_of_disjoint dis]
    unfold A B
    rw [card_image_of_injective _ root_inj,card_image_of_injective _ inj,
      card_product,card_univ,Fintype.card_fin,ih,sum_range_succ' _ (m+1)]
    simp only [pow_succ,← sum_mul,pow_zero]
    conv_rhs => rw [Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_assoc,Nat.add_comm]

/-- Parent and child slot uniquely encode an added undirected edge. -/
noncomputable def added (S : Finset V) (k : ℕ) :
    Finset (Branch V k × Slot k) := words S k k ×ˢ univ

noncomputable def newEdges (S : Finset V) (k : ℕ) : ℕ :=
  S.card * ∑ i ∈ range (k+1), (k+4)^(i+1)

theorem added_card (S : Finset V) (k : ℕ) : (added S k).card = newEdges S k := by
  unfold added newEdges
  rw [card_product,words_card,card_univ,Fintype.card_fin]
  simp only [pow_succ,← sum_mul,Nat.mul_assoc]

theorem added_iff (x : Branch V k) (i : Slot k) :
    (x,i) ∈ added S k ↔ x.1 ∈ S ∧ depth x ≤ k := by
  simp [added,word_iff]

end Sharp.Lift
