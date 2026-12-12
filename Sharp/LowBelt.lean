import Sharp.LowBase
namespace Low

variable {V : Type} {g : V → V → Prop} {P B : V → Prop}

/-- The vertices in P have all their neighbours in B, and every vertex of B
has at least two neighbours in P. -/
structure Belt (g : V → V → Prop) (P B : V → Prop) : Prop where
  disj : ∀ {x}, P x → ¬B x
  right : ∀ {x y}, P x → g x y → B y
  two : ∀ {y}, B y → ∃ x z, P x ∧ P z ∧ x ≠ z ∧ g y x ∧ g y z

namespace Belt

noncomputable def left (g : V → V → Prop) (P B : V → Prop) (x : V) :=
  P x ∨ ∃ y, B y ∧ g x y

variable {x y z : V}

theorem other (b : Belt g P B) (h : Subcubic g) (hy : B y)
    (e : g x y) (nx : ¬P x) (i : g y z) (nz : z ≠ x) : P z := by
  obtain ⟨u,v,pu,pv,ne,a,c⟩ := b.two hy
  have xu : x ≠ u := fun t => nx (t.symm ▸ pu)
  have xv : x ≠ v := fun t => nx (t.symm ▸ pv)
  rcases h.full a c (h.rev e) ne xu.symm xv.symm i with rfl | rfl | eq
  · exact pu
  · exact pv
  · exact (nz eq).elim

/-- Every additional left vertex reaches two distinct right vertices.
This holds even if the right class contains low-degree vertices. -/
theorem second (b : Belt g P B) (h : Subcubic g) (co : Covered g)
    (hy : B y) (e : g x y) (nx : ¬P x) : ∃ z, B z ∧ y ≠ z ∧ g x z := by
  obtain ⟨u,z,q⟩ := co e
  exact ⟨z,b.right (b.other h hy e nx q.b q.e.symm) q.c,q.f,h.rev q.d⟩

theorem separate (b : Belt g P B) (h : Subcubic g) (co : Covered g)
    (hx : left g P B x) : ¬B x := by
  by_cases px : P x
  · exact b.disj px
  obtain ⟨u,hu,e⟩ := hx.resolve_left px
  obtain ⟨v,hv,uv,ev⟩ := b.second h co hu e px
  intro bx
  exact b.disj (b.other h bx (h.rev e) (fun p => b.disj p hu) ev uv.symm) hv

/-- A third edge at an additional left vertex must also end in B. -/
theorem closed (b : Belt g P B) (h : Subcubic g) (co : Covered g)
    (hx : left g P B x) (i : g x z) : B z := by
  by_cases px : P x
  · exact b.right px i
  obtain ⟨u,hu,e⟩ := hx.resolve_left px
  obtain ⟨v,hv,uv,ev⟩ := b.second h co hu e px
  by_cases zu : z = u
  · exact zu.symm ▸ hu
  by_cases zv : z = v
  · exact zv.symm ▸ hv
  obtain ⟨t,r,q⟩ := co i
  have br : B r := by
    rcases h.full e ev i uv (Ne.symm zu) (Ne.symm zv) (h.rev q.d) with rfl|rfl|eq
    · exact hu
    · exact hv
    · exact (q.f eq.symm).elim
  exact b.right (b.other h br (h.rev q.d) px (h.rev q.c) q.e.symm) (h.rev q.b)

theorem color (b : Belt g P B) (h : Subcubic g) (ih : Smaller g)
    (co : Covered g) (px : P x) (e : g x y) (f : V → V → Fin 3)
    (l : ∀ {t u v}, left g P B t → B u → B v →
      g t u → g t v → f t u = f t v → u = v)
    (r : ∀ {t u v}, B t → g t u → g t v → f u t = f v t → u = v) : Colors g := by
  classical
  let S := fun t => left g P B t ∨ B t
  let c := fun t u => if B t then f u t else f t u
  have get {t u} (bt : B t) (i : g t u) : left g P B u := .inr ⟨t,bt,h.rev i⟩
  refine block h ih S c (.inl (.inl px)) e ?_ ?_ ?_
  · intro t u ht i
    exact ht.elim (fun j => .inr (b.closed h co j i)) (fun j => .inl (get j i))
  · intro t u ht i
    rcases ht with j|j
    · simp only [c,if_neg (b.separate h co j),if_pos (b.closed h co j i)]
    · simp only [c,if_pos j,if_neg (b.separate h co (get j i))]
  · intro t u v ht i j eq
    rcases ht with a|a
    · simp only [c,if_neg (b.separate h co a)] at eq
      exact l a (b.closed h co a i) (b.closed h co a j) i j eq
    · simp only [c,if_pos a] at eq
      exact r a i j eq

end Belt
end Low
