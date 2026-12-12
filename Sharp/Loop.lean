import Sharp.Signal
import Mathlib.Order.Interval.Finset.Nat
namespace Sharp
open Finset

noncomputable def back (m : ℕ) (s : Slot) :=
  if s = (0,0) then (0,m) else if s = (0,m) then (0,0) else s

theorem reverse_back (m) : Function.Involutive (back m) := by
  intro s
  unfold back
  split_ifs <;> simp_all

def strip (m : ℕ) : Sites := fun i k => i=0 ∧ k < 4*(m+1)

noncomputable def loopGraph (m : ℕ) := G (strip m) (pin (back m))

theorem closed {m : ℕ} (hm : 0 < m) :
    Simple (loopGraph m) ∧
    (∃ S : Finset Node, ∀ x y, loopGraph m x y → x ∈ S ∧ y ∈ S) ∧
    Degree (loopGraph m) 5 ∧ Index (loopGraph m) 5 ∧ Forces (loopGraph m) := by
  have a := parameters (reverse_back m) (show strip m 0 0 from ⟨rfl,by omega⟩)
  have fin := finite_graph (A:=strip m) (n:=1) (m:=4*(m+1))
    (fun i _ e => ⟨by rw [e.1]; decide,e.2⟩) (pin (back m))
  refine ⟨graph ..,⟨_,fin.2⟩,a.1,a.2,?_⟩
  intro C c p s
  exact conflict (reverse_back m) p s 0 0 0 m (by simp [back]) (fun e => hm.ne (Prod.mk.inj e).2)
    (fun _ h => ⟨rfl,by omega⟩) (fun _ h => ⟨rfl,by omega⟩) rfl

private theorem cut {m r : ℕ} (hr : 0 < r) (le : r ≤ m) :
    Free (G (fun i k => strip m i k ∧ k ≠ 4*r) (pin (back m))) 5 := by
  let t : Slot → Fin 5 := fun s => if s.2 < r then 0 else 1
  have d : ∀ s, back m s ≠ s → t s ≠ t (back m s) := by
    intro s
    by_cases h : s = (0,0)
    · simp [h,t,back,hr,not_lt.mpr le]
    by_cases u : s = (0,m)
    · rw [show back m s = (0,0) by simp [back,h,u]]
      simp [t,u,hr,not_lt.mpr le]
    simp only [back,if_neg h,if_neg u,ne_eq,not_true_eq_false,IsEmpty.forall_iff]
  have e (i k : ℕ) (h : strip m i k ∧ k ≠ 4*r) (hh : strip m i (k+1) ∧ k+1 ≠ 4*r) :
      t (i,k/4) = t (i,(k+1)/4) := by
    simp only [t]
    split_ifs <;> first | rfl | omega
  obtain ⟨c,p,s,_⟩ := prescribe (by decide : 5 ≤ 5) (reverse_back m) t e d
  exact ⟨c,p,s⟩

theorem long (N : ℕ) (g : Node → Node → Prop) (S : Finset Node)
    (_ : Simple g) (sub : ∀ x y, g x y → loopGraph (N+1) x y)
    (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S) (hf : Forces g) : N < S.card := by
  let I := S.image (fun x => x.2.2/4)
  have inc : Icc 1 (N+1) ⊆ I := by
    intro r hr
    obtain ⟨hr,le⟩ := mem_Icc.mp hr
    by_contra gap
    obtain ⟨c,p,s⟩ := cut hr le
    have holds (i k a) (ha : a ≠ 9) (e : loc (pin (back (N+1))) i k a ∈ S) : k ≠ 4*r := by
      intro he
      apply gap
      refine mem_image.mpr ⟨_,e,?_⟩
      simp only [loc,if_neg ha]
      split_ifs <;> dsimp only <;> omega
    have pull {x y} (e : g x y) :
        G (fun i k => strip (N+1) i k ∧ k ≠ 4*r) (pin (back (N+1))) x y := by
      obtain ⟨i,k,t,a,b,d,rfl,rfl⟩ := sub _ _ e
      refine cell ⟨t,?_⟩ d
      by_cases ha : a=9
      · exact holds _ _ b (by rintro rfl; subst a; exact ir 9 d) (sp _ _ e).2
      · exact holds _ _ a ha (sp _ _ e).1
    exact hf _ c ⟨fun e => p.sym (pull e),fun e f => p.inj (pull e) (pull f)⟩
      (fun _ _ _ _ a b d e => s (pull a) (pull b) (pull d) (pull e))
  have := (card_le_card inc).trans (card_image_le (f:=fun x : Node => x.2.2/4) (s:=S))
  rw [Nat.card_Icc] at this
  omega

end Sharp
