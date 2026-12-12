import Sharp.LiftExact
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Sharp.Lift
open Finset
variable {T V : Type} {k d q a : ℕ} {g : V → V → Prop} {S : Finset V}
  {t : List (T × T)}

/-- An interval on the base gives an explicit interval on the lift. -/
theorem lift_interval (ht : Sprout t k) (sg : Simple g)
    (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S)
    (deg : Degree g d) (idx : Index g d) (hd : 1 ≤ d)
    {l u : ℕ} (interval : ∀ a, Exact g a ↔ l ≤ a ∧ a ≤ u) (lu : l ≤ u) (q : ℕ) :
    ExactOf t (Tree g S k) q ↔ max (bound d k) l ≤ q ∧ q ≤ u + newEdges S k := by
  rw [exact_lift ht sg sp deg idx hd]
  constructor
  · rintro ⟨h,a,ha,ex,le⟩
    obtain ⟨lo,hi⟩ := (interval a).mp ex
    omega
  · rintro ⟨h,le⟩
    exact ⟨by omega,min u q,by omega,(interval _).mpr (by omega),by omega⟩

/-- An exact colour consumes both orientations of a representative edge. -/
private theorem used_bound (sg : Simple g)
    (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S) (dg : AtMost g d)
    (ex : Exact g a) : 2 * a ≤ S.card * d := by
  classical
  let B (x : V) := (S.filter (g x)).image (fun y => (x,y))
  let E := S.biUnion B
  have upper : E.card ≤ S.card * d := by
    calc
      E.card ≤ ∑ x ∈ S, (B x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ S, d := sum_le_sum (fun x _ =>
        card_image_le.trans (dg _ _ (fun _ h => (mem_filter.mp h).2)))
      _ = S.card * d := by simp
  obtain ⟨c,p,_,hit⟩ := ex
  choose x y adj col using hit
  let rep (u : Bool × Fin a) :=
    if u.1 then (x u.2,y u.2) else (y u.2,x u.2)
  have inside (u) : (rep u) ∈ E := by
    have e : g (rep u).1 (rep u).2 := by
      rcases u with ⟨_|_,i⟩
      · exact sg.2 _ _ (adj i)
      · exact adj i
    have h := sp _ _ e
    exact mem_biUnion.mpr ⟨_,h.1,mem_image.mpr ⟨_,mem_filter.mpr ⟨h.2,e⟩,rfl⟩⟩
  have colour (u) : c (rep u).1 (rep u).2 = u.2 := by
    rcases u with ⟨_|_,i⟩
    · exact (p.sym (adj i)).symm.trans (col i)
    · exact col i
  have inj : Function.Injective rep := by
    rintro ⟨r,i⟩ ⟨s,j⟩ he
    have ij : i = j := (colour (r,i)).symm.trans
      ((congrArg (fun z => c z.1 z.2) he).trans (colour (s,j)))
    subst j
    have ne : x i ≠ y i := fun h => sg.1 (y i) (h ▸ adj i)
    cases r <;> cases s
    · rfl
    · exact False.elim (ne (congrArg Prod.snd he))
    · exact False.elim (ne (congrArg Prod.fst he))
    · rfl
  have le := card_le_card_of_injOn (s:=univ) (t:=E) rep (fun u _ => inside u) inj.injOn
  simpa only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using le.trans upper

/-- In this degree range the attached forests fill gaps even if the
original spectrum is disconnected. -/
theorem lift_no_gap (ht : Sprout t k) (sg : Simple g)
    (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S)
    (deg : Degree g d) (idx : Index g d) (hd : 1 ≤ d)
    (small : d ≤ 2 * ∑ i ∈ range (k+1), (k+4)^(i+1))
    {l u q : ℕ} (lo : ExactOf t (Tree g S k) l) (hi : ExactOf t (Tree g S k) u)
    (lq : l ≤ q) (qu : q ≤ u) : ExactOf t (Tree g S k) q := by
  obtain ⟨hl,a,ha,ea,_⟩ := (exact_lift ht sg sp deg idx hd l).mp lo
  obtain ⟨_,b,_,eb,hu⟩ := (exact_lift ht sg sp deg idx hd u).mp hi
  have hb : 2 * b ≤ 2 * newEdges S k := by
    unfold newEdges
    rw [Nat.mul_left_comm 2 S.card]
    exact (used_bound sg sp deg.1 eb).trans (Nat.mul_le_mul_left _ small)
  rw [exact_lift ht sg sp deg idx hd]
  refine ⟨hl.trans lq,?_⟩
  by_cases h : q ≤ a + newEdges S k
  · exact ⟨a,ha.trans lq,ea,h⟩
  · exact ⟨b,by omega,eb,qu.trans hu⟩

end Sharp.Lift
