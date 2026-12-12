import Sharp.LowPeel

namespace Low
open Finset
variable {V : Type} {g : V → V → Prop} {x y z w : V}

noncomputable def UniqueAt (g : V → V → Prop) (x y z w : V) :=
  ∀ d u, Quad g x y d u → d = z ∧ u = w

/-- Mark every edge in more than one square, and every edge opposite one
of these. No choice of representatives is needed. -/
noncomputable def Rung (g : V → V → Prop) (x y : V) :=
  ∃ z w, Quad g x y z w ∧ (¬UniqueAt g x y z w ∨ ¬UniqueAt g z w x y)

noncomputable def Sparse (g : V → V → Prop) :=
  ∀ ⦃x y z w⦄, Quad g x y z w → ¬UniqueAt g x y z w → ¬UniqueAt g y z w x → False

namespace Rung

private theorem backwards (h : Subcubic g) (m : ¬UniqueAt g x y z w) :
    ¬UniqueAt g y x w z :=
  fun u => m fun _ _ t => (u _ _ (t.flip h)).symm

theorem rev (h : Subcubic g) (r : Rung g x y) : Rung g y x := by
  obtain ⟨_,_,q,s⟩ := r
  exact ⟨_,_,q.flip h,s.imp (backwards h) (backwards h)⟩

theorem read (r : Rung g x y) (q : Quad g x y z w) :
    ¬UniqueAt g x y z w ∨ ¬UniqueAt g z w x y := by
  by_cases m : UniqueAt g x y z w
  · obtain ⟨a,b,p,s⟩ := r
    obtain ⟨rfl,rfl⟩ := m a b p
    exact s
  · exact .inl m

theorem across (r : Rung g x y) (q : Quad g x y z w) : Rung g z w :=
  ⟨_,_,q.rot.rot,(r.read q).symm⟩

private theorem opposed (h : Subcubic g) (s : Sparse g) (q : Quad g x y z w)
    (r : Rung g x y) (p : Rung g x w) : False := by
  rcases r.read q with a|a <;> rcases (rev h p).read q.rot.rot.rot with b|b
  · exact s q.rot.rot.rot b a
  · exact s q a b
  · exact s q.rot.rot a b
  · exact s q.rot b a

/-- A pair of marked edges at a common vertex would either sit on one
square, or their witnessing squares would share a third edge there. -/
theorem matching (h : Subcubic g) (s : Sparse g)
    (r : Rung g x y) (t : Rung g x z) : y = z := by
  apply Classical.byContradiction
  intro yz
  obtain ⟨a,b,p,_⟩ := (show Rung g x y from r)
  obtain ⟨d,e,q,_⟩ := (show Rung g x z from t)
  have bz : b ≠ z := by
    rintro rfl
    exact opposed h s p r t
  have ey : e ≠ y := by
    rintro rfl
    exact opposed h s q t r
  have eb := h.extra p.a q.a yz (h.rev p.d) (h.rev q.d) p.f.symm bz ey q.f.symm
  subst e
  have many : ¬UniqueAt g b x y a := fun m => yz (m _ _ q.rot.rot.rot).1.symm
  exact opposed h s p r (rev h ⟨_,_,p.rot.rot.rot,.inl many⟩)

private theorem third (h : Subcubic g) (co : Covered g)
    {a : V} (p : Quad g x y a z) (ny : ¬Rung g x y) (nz : ¬Rung g x z)
    (i : g x w) (wy : w ≠ y) (wz : w ≠ z) : False := by
  obtain ⟨d,e,q⟩ := co i
  have last := h.full p.a (h.rev p.d) i p.f wy.symm wz.symm (h.rev q.d)
  rcases last with rfl | rfl | eq
  · exact ny ⟨_,_,p,.inl (fun u => wz (u _ _ (q.flip h).rot).2)⟩
  · exact nz ⟨_,_,(p.flip h).rot,.inl (fun u => wy (u _ _ (q.flip h).rot).2)⟩
  · exact q.f eq.symm

/-- Three unmarked edges at a vertex would need two distinct squares
using one of the three twice. -/
theorem rest (h : Subcubic g) (co : Covered g) : Bound (fun a b => g a b ∧ ¬Rung g a b) 2 := by
  classical
  intro t T all
  apply le_of_not_gt
  intro large
  have card := le_antisymm (h.deg t T (fun a m => (all a m).1)) (show 3 ≤ T.card from large)
  obtain ⟨a,b,d,ab,ad,bd,rfl⟩ := card_eq_three.mp card
  obtain ⟨i,ai⟩ := all a (by simp)
  obtain ⟨j,bj⟩ := all b (by simp)
  obtain ⟨k,dk⟩ := all d (by simp)
  obtain ⟨r,u,p⟩ := co i
  rcases (h.full i j k ab ad bd (h.rev p.d)).resolve_left p.f.symm with rfl|rfl
  · exact third h co p ai bj k ad.symm bd.symm
  · exact third h co p ai dk j ab.symm bd

end Rung

/-- A matching in the fourth colour and a greedy three-colouring elsewhere.
The fifth colour is only needed off the square subgraph. -/
theorem four_on_squares [Fintype V] (h : Subcubic g) (co : Covered g) (s : Sparse g) :
    ∃ f : V → V → Fin 5, Nice g f ∧ ∀ x y, (f x y).val < 4 := by
  classical
  let t := fun a b => g a b ∧ ¬Rung g a b
  have sub : Subcubic t :=
    ⟨fun _ i => h.irr _ i.1,fun i => ⟨h.rev i.1,fun m => i.2 (Rung.rev h m)⟩,
      fun a T ht => h.deg a T (fun b hb => (ht _ hb).1)⟩
  obtain ⟨c,hc⟩ := greedy sub (Rung.rest h co)
  let up := fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin 5)
  let f := fun a b => if Rung g a b then (3 : Fin 5) else up (c a b)
  have neq (i : Fin 3) : up i ≠ 3 := by
    intro eq
    have e : i.val = 3 := congrArg (fun j : Fin 5 => j.val) eq
    omega
  have equal {a b d u} (p : Quad g a b d u) (r : Rung g a b) : f a b = f d u := by
    simp only [f,if_pos r,if_pos (r.across p)]
  have diff {a b d} (i : t a b) (j : t b d) (ne : a ≠ d) :
      c a b ≠ c b d := fun eq => ne (hc.inj (sub.rev i) j ((hc.sym i).symm.trans eq))
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · intro a b i
    by_cases r : Rung g a b
    · simp only [f,if_pos r,if_pos (Rung.rev h r)]
    · simp only [f,if_neg r,if_neg (show ¬Rung g b a from fun m => r (Rung.rev h m))]
      exact congrArg up (hc.sym ⟨i,r⟩)
  · intro a b d i j eq
    by_cases r : Rung g a b <;> by_cases m : Rung g a d
    · exact Rung.matching h s r m
    · simp only [f,if_pos r,if_neg m] at eq
      exact (neq _ eq.symm).elim
    · simp only [f,if_neg r,if_pos m] at eq
      exact (neq _ eq).elim
    · simp only [f,if_neg r,if_neg m] at eq
      exact hc.inj ⟨i,r⟩ ⟨j,m⟩ (Fin.ext (congrArg (fun v : Fin 5 => v.val) eq))
  · intro a b d u p
    by_cases ab : Rung g a b
    · exact .inl (equal p ab)
    by_cases bd : Rung g b d
    · exact .inr (equal p.rot bd)
    have du : ¬Rung g d u := fun m => ab (m.across p.rot.rot)
    have ua : ¬Rung g u a := fun m => bd (m.across p.rot.rot.rot)
    simp only [f,if_neg ab,if_neg bd,if_neg du,if_neg ua]
    have i : t a b := ⟨p.a,ab⟩
    have j : t b d := ⟨p.b,bd⟩
    have k : t d u := ⟨p.c,du⟩
    have l : t u a := ⟨p.d,ua⟩
    exact (three_repeat _ _ _ _ (diff i j p.e) (diff j k p.f)
      (diff k l p.e.symm) (diff l i p.f.symm)).imp (congrArg up) (congrArg up)
  · intro a b
    unfold f
    split
    · decide
    · exact Nat.lt_succ_of_lt (c a b).isLt

end Low
