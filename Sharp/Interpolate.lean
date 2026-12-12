import Sharp.Base

namespace Sharp

/-- All q labels must occur on actual edges. -/
def Exact {V : Type} (g : V → V → Prop) (q : ℕ) :=
  ∃ c : V → V → Fin q, Proper g c ∧ Safe g c ∧ ∀ a, ∃ x y, g x y ∧ c x y = a

/-- Between a proper coarsening and a safe proper refinement, one may
choose any intermediate number of *used* colours. The coarse colouring
need not be surjective. Only the endpoints of edges need finite support. -/
theorem interpolate {V D : Type} {g : V → V → Prop} {q : ℕ}
    {c : V → V → Fin q} {d : V → V → D}
    (p : Proper g c) (r : Proper g d) (s : Safe g d)
    (co : ∀ x y z w, g x y → g z w → d x y = d z w → c x y = c z w)
    (fin : ∃ S : Finset V, ∀ x y, g x y → x ∈ S ∧ y ∈ S)
    (big : ∃ S : Finset D, q ≤ S.card ∧ ∀ a ∈ S, ∃ x y, g x y ∧ d x y = a) :
    Exact g q := by
  classical
  obtain ⟨nodes,hn⟩ := fin
  obtain ⟨large,hl,used⟩ := big
  let U := Finset.univ.filter fun a : Fin q =>
    ∃ x ∈ nodes, ∃ y ∈ nodes, g x y ∧ c x y = a
  have memU (x y) (h : g x y) : c x y ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,(hn x y h).1,y,(hn x y h).2,h,rfl⟩
  have hit (i : ↥U) : ∃ e : V × V, g e.1 e.2 ∧ c e.1 e.2 = i.val := by
    obtain ⟨x,_,y,_,h,k⟩ := (Finset.mem_filter.mp i.property).2
    exact ⟨(x,y),h,k⟩
  choose edge hEdge hCoarse using hit
  let rep (i : ↥U) := d (edge i).1 (edge i).2
  let seed := U.attach.image rep
  have bound : seed.card ≤ q := by
    calc
      seed.card ≤ U.attach.card := Finset.card_image_le
      _ = U.card := Finset.card_attach
      _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_card (Finset.subset_univ U)
      _ = q := by simp
  have upper : q ≤ (seed ∪ large).card :=
    hl.trans (Finset.card_le_card Finset.subset_union_right)
  obtain ⟨chosen,start,stop,size⟩ :=
    Finset.exists_subsuperset_card_eq Finset.subset_union_left bound upper
  have inside (i : ↥U) : rep i ∈ chosen :=
    start (Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩)
  let number : ↥chosen ≃ Fin q :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe chosen).trans size)
  -- Keep chosen fine colours unchanged. Unchosen ones collapse to the
  -- representative of their own coarse class.
  let label (a : Fin q) (b : D) :=
    if h : b ∈ chosen then number ⟨b,h⟩
    else if k : a ∈ U then number ⟨rep ⟨a,k⟩,inside ⟨a,k⟩⟩ else a
  let f := fun x y => label (c x y) (d x y)
  have keep (x y) (h : d x y ∈ chosen) : f x y = number ⟨d x y,h⟩ := by
    simp only [f,label,dif_pos h]
  have witness (x y) (h : g x y) : ∃ u v, g u v ∧ c x y = c u v ∧
      ∃ k : d u v ∈ chosen, f x y = number ⟨d u v,k⟩ := by
    by_cases a : d x y ∈ chosen
    · exact ⟨x,y,h,rfl,a,keep x y a⟩
    let i : ↥U := ⟨c x y,memU x y h⟩
    refine ⟨(edge i).1,(edge i).2,hEdge i,(hCoarse i).symm,inside i,?_⟩
    simp only [f,label,dif_neg a,dif_pos (memU x y h)]
    rfl
  have agree (x y z w) (e : g x y) (k : g z w) (eq : d x y = d z w) :
      f x y = f z w := by
    unfold f
    rw [co _ _ _ _ e k eq,eq]
  refine ⟨f,⟨?_,?_⟩,?_,?_⟩
  · intro x y e
    unfold f
    rw [p.sym e,r.sym e]
  · intro x y z e k eq
    obtain ⟨a,b,ab,h₁,_,u⟩ := witness x y e
    obtain ⟨i,j,ij,h₂,_,v⟩ := witness x z k
    have same := number.injective (u.symm.trans (eq.trans v))
    exact p.inj e k (h₁.trans ((co a b i j ab ij (congrArg Subtype.val same)).trans h₂.symm))
  · intro x y z w a b t u m n
    exact (s a b t u m n).imp (agree x y z w a t) (agree y z w x b u)
  · intro i
    let a := number.symm i
    have present : ∃ x y, g x y ∧ d x y = a.val := by
      rcases Finset.mem_union.mp (stop a.property) with h|h
      · obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
        exact ⟨_,_,hEdge j,e⟩
      exact used _ h
    obtain ⟨x,y,e,k⟩ := present
    have hc : d x y ∈ chosen := k.symm ▸ a.property
    refine ⟨x,y,e,(keep x y hc).trans ?_⟩
    have he : (⟨d x y,hc⟩ : ↥chosen) = a := Subtype.ext k
    rw [he]
    exact number.apply_symm_apply i

end Sharp
