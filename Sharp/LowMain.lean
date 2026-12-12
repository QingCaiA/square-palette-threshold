import Sharp.LowCube
import Sharp.LowRungs

namespace Low
open Finset
variable {V : Type} {g : V → V → Prop} {x y z w : V}

/-- Two distinct squares at the same edge use different exits at each end,
unless they already exhibit a two-row bundle. -/
private theorem exits (h : Subcubic g) (ih : Smaller g) (co : Covered g)
    (n : ¬Colors g) (q : Quad g x y z w) (bad : ¬UniqueAt g x y z w) :
    ∃ r s, Quad g x y r s ∧ r ≠ z ∧ s ≠ w := by
  apply Classical.byContradiction
  intro hn
  apply bad
  intro r s t
  by_cases rz : r = z
  · subst r
    refine ⟨rfl,Classical.byContradiction fun sw => n ?_⟩
    exact bundle_color h ih co (u:=x) (v:=z) (x:=y) (y:=w) (z:=s)
      ⟨q.e,q.f,t.f,Ne.symm sw,q.a,h.rev q.d,h.rev t.d,h.rev q.b,q.c,t.c⟩
  by_cases sw : s = w
  · subst s
    exact (n (bundle_color h ih co (u:=y) (v:=w) (x:=x) (y:=z) (z:=r)
      ⟨q.f,q.e,t.e,Ne.symm rz,h.rev q.a,q.b,t.b,q.d,h.rev q.c,h.rev t.c⟩)).elim
  exact (hn ⟨r,s,t,rz,sw⟩).elim

private theorem adjacent (h : Subcubic g) (ih : Smaller g) (co : Covered g)
    (n : ¬Colors g) (q : Quad g x y z w)
    (a : ¬UniqueAt g x y z w) (b : ¬UniqueAt g y z w x) : False := by
  obtain ⟨r,s,t,rz,_⟩ := exits h ih co n q a
  obtain ⟨u,v,p,_,vx⟩ := exits h ih co n q.rot b
  have vr := h.extra (h.rev q.a) q.b q.e t.b (h.rev p.d) t.e.symm rz vx p.f.symm
  subst v
  exact n (corner_color h ih co (u:=y) (x:=x) (y:=z) (z:=r) (a:=u) (b:=s) (c:=w)
    ⟨q.e,t.e,rz.symm,p.e,t.f,q.f,h.rev q.a,q.b,t.b,h.rev p.b,p.c,t.d,h.rev t.c,q.d,h.rev q.c⟩)

private theorem step [Fintype V] (h : Subcubic g) (ih : Smaller g) : Colors g := by
  apply Classical.byContradiction
  intro n
  have co : Covered g := by
    intro a b e
    exact Classical.byContradiction fun miss => n (isolated h ih e miss)
  have sparse : Sparse g := by
    intro _ _ _ _ q
    exact adjacent h ih co n q
  obtain ⟨f,hf,_⟩ := four_on_squares h co sparse
  exact n ⟨f,hf⟩

theorem colors [Fintype V] (g : V → V → Prop) (h : Subcubic g) : Colors g :=
  by_size g h Colors fun _ t ih => step t ih

/-- Every finite simple graph of maximum degree at most three admits a
proper edge colouring from five available colours with no rainbow square. -/
theorem subcubic [Fintype V] (g : V → V → Prop) (ir : ∀ x, ¬g x x)
    (sy : ∀ x y, g x y → g y x)
    (de : ∀ x (T : Finset V), (∀ y ∈ T, g x y) → T.card ≤ 3) :
    ∃ c : V → V → Fin 5,
      (∀ x y, g x y → c x y = c y x) ∧
      (∀ x y z, g x y → g x z → c x y = c x z → y = z) ∧
      ∀ x y z w, g x y → g y z → g z w → g w x → x ≠ z → y ≠ w →
        c x y = c z w ∨ c y z = c w x := by
  obtain ⟨c,t⟩ := colors g ⟨ir,fun e => sy _ _ e,de⟩
  exact ⟨c,fun _ _ i => t.sym i,fun _ _ _ i j => t.inj i j,
    fun _ _ _ _ a b d e i j => t.sq ⟨a,b,d,e,i,j⟩⟩

end Low
