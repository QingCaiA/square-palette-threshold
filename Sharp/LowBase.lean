import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

open Finset
namespace Low
variable {V : Type} {g : V → V → Prop} {x y z w : V}

structure Subcubic (g : V → V → Prop) : Prop where
  irr : ∀ x, ¬g x x
  rev : ∀ {x y}, g x y → g y x
  deg : ∀ x (T : Finset V), (∀ y ∈ T, g x y) → T.card ≤ 3

structure Quad (g : V → V → Prop) (x y z w : V) : Prop where
  a : g x y
  b : g y z
  c : g z w
  d : g w x
  e : x ≠ z
  f : y ≠ w

theorem Quad.rot (q : Quad g x y z w) : Quad g y z w x :=
  ⟨q.b,q.c,q.d,q.a,q.f,q.e.symm⟩

theorem Quad.flip (q : Quad g x y z w) (h : Subcubic g) : Quad g y x w z :=
  ⟨h.rev q.a,h.rev q.d,h.rev q.c,h.rev q.b,q.f,q.e⟩

theorem Subcubic.sep (h : Subcubic g) (e : g x y) : x ≠ y := by
  rintro rfl
  exact h.irr _ e

/-- A full star has no other neighbour. -/
theorem Subcubic.full (h : Subcubic g) {t : V} (a : g t x) (b : g t y) (c : g t z)
    (d : x ≠ y) (e : x ≠ z) (f : y ≠ z) (i : g t w) : w = x ∨ w = y ∨ w = z := by
  classical
  have hc : ({x,y,z} : Finset V).card = 3 := card_eq_three.mpr ⟨x,y,z,d,e,f,rfl⟩
  have he : ({x,y,z} : Finset V) = insert w {x,y,z} := by
    apply eq_of_subset_of_card_le (subset_insert ..)
    rw [hc]
    apply h.deg t
    simp only [mem_insert,mem_singleton]
    rintro u (rfl|rfl|rfl|rfl) <;> assumption
  have hm : w ∈ ({x,y,z} : Finset V) := he.symm ▸ mem_insert_self ..
  simpa only [mem_insert,mem_singleton] using hm

theorem Subcubic.extra (h : Subcubic g) {t : V} (a : g t x) (b : g t y) (d : x ≠ y)
    (c : g t z) (i : g t w) (zx : z ≠ x) (zy : z ≠ y) (wx : w ≠ x) (wy : w ≠ y) : w = z :=
  ((h.full a b c d zx.symm zy.symm i).resolve_left wx).resolve_left wy

structure Nice (g : V → V → Prop) (c : V → V → Fin 5) : Prop where
  sym : ∀ {x y}, g x y → c x y = c y x
  inj : ∀ {x y z}, g x y → g x z → c x y = c x z → y = z
  sq : ∀ {x y z w}, Quad g x y z w → c x y = c z w ∨ c y z = c w x

noncomputable def Colors (g : V → V → Prop) := ∃ c, Nice g c

noncomputable def Smaller (g : V → V → Prop) : Prop :=
  ∀ r : V → V → Prop, (∀ x y, r x y → g x y) → (∀ x y, r x y → r y x) →
    (∃ x y, g x y ∧ ¬r x y) → Colors r

noncomputable def Covered (g : V → V → Prop) :=
  ∀ ⦃x y⦄, g x y → ∃ z w, Quad g x y z w

theorem three_repeat (a b c d : Fin 3) (ab : a ≠ b) (bc : b ≠ c)
    (cd : c ≠ d) (da : d ≠ a) : a = c ∨ b = d := by
  omega

/-- Peel a closed subgraph that is properly colourable in three colours. -/
theorem block (h : Subcubic g) (ih : Smaller g) (S : V → Prop) (f : V → V → Fin 3)
    (one : S x) (edge : g x y)
    (cl : ∀ {a b}, S a → g a b → S b)
    (sy : ∀ {a b}, S a → g a b → f a b = f b a)
    (ri : ∀ {a b d}, S a → g a b → g a d → f a b = f a d → b = d) :
    Colors g := by
  classical
  let r := fun a b => g a b ∧ ¬ S a
  have rev (a b) (e : r a b) : r b a :=
    ⟨h.rev e.1,fun hb => e.2 (cl hb (h.rev e.1))⟩
  obtain ⟨c,hc⟩ := ih r (fun _ _ e => e.1) rev ⟨x,y,edge,fun e => e.2 one⟩
  let up := fun u : Fin 3 => (⟨u.val,by omega⟩ : Fin 5)
  let t := fun a b => if S a then up (f a b) else c a b
  have outside {a b} (ha : ¬ S a) (e : g a b) : ¬ S b := (rev a b ⟨e,ha⟩).2
  have diff {a b d} (ha : S a) (ab : g a b) (bd : g b d) (ne : a ≠ d) :
      f a b ≠ f b d := fun he => ne (ri (cl ha ab) (h.rev ab) bd ((sy ha ab).symm.trans he))
  refine ⟨t,?_,?_,?_⟩
  · intro a b ab
    by_cases ha : S a
    · simp only [t,if_pos ha,if_pos (cl ha ab),sy ha ab]
    · simpa only [t,if_neg ha,if_neg (outside ha ab)] using hc.sym (x:=a) (y:=b) ⟨ab,ha⟩
  · intro a b d ab ad eq
    by_cases ha : S a
    · simp only [t,if_pos ha] at eq
      exact ri ha ab ad (Fin.ext (congrArg (fun u : Fin 5 => u.val) eq))
    · simp only [t,if_neg ha] at eq
      exact hc.inj ⟨ab,ha⟩ ⟨ad,ha⟩ eq
  · intro a b d e q
    by_cases ha : S a
    · have hb := cl ha q.a
      have hd := cl hb q.b
      have he := cl hd q.c
      simp only [t,if_pos ha,if_pos hb,if_pos hd,if_pos he]
      exact (three_repeat _ _ _ _ (diff ha q.a q.b q.e) (diff hb q.b q.c q.f)
        (diff hd q.c q.d q.e.symm) (diff he q.d q.a q.f.symm)).imp
          (congrArg up) (congrArg up)
    · have hb := outside ha q.a
      have hd := outside hb q.b
      have he := outside hd q.c
      simp only [t,if_neg ha,if_neg hb,if_neg hd,if_neg he]
      exact hc.sq ⟨⟨q.a,ha⟩,⟨q.b,hb⟩,⟨q.c,hd⟩,⟨q.d,he⟩,q.e,q.f⟩

end Low
