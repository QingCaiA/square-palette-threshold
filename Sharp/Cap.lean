import Sharp.Transfer
import Sharp.Interpolate

namespace Sharp
open Finset

private theorem extra_colours {C : Type} {A : Sites} {P : Ports} {c : Node → Node → C}
    (p : Proper (G A P) c) (s : Safe (G A P) c) (i k : ℕ)
    (pre : ∀ l ≤ k, A i l) :
    ∃ U : Finset C, U.card ≤ 5 ∧ ∀ a b, Edge a b →
      c (loc P i k a) (loc P i k b) = readOut P c i ∨
      c (loc P i k a) (loc P i k b) ∈ U := by
  let f := loc P i k
  let d := fun a b => c (f a) (f b)
  have emb (a b) (e : Edge a b) : G A P (f a) (f b) := cell (pre k le_rfl) e
  have inj : Function.Injective f := loc_inj ..
  have proper : Proper Edge d :=
    ⟨fun e => p.sym (emb _ _ e),
      fun e h u => inj (p.inj (emb _ _ e) (emb _ _ h) u)⟩
  have safe : Safe Edge d := by
    intro _ _ _ _ a b u v m n
    exact s (emb _ _ a) (emb _ _ b) (emb _ _ u) (emb _ _ v) (inj.ne m) (inj.ne n)
  obtain ⟨U,hU,t⟩ := six d proper safe
  have eq : d 4 5 = readOut P c i :=
    (force p s f inj emb).2.symm.trans
      ((proper.sym (show Edge 8 9 by decide)).trans (signal p s i k pre))
  exact ⟨U,hU,fun a b e => (t a b e).imp_left (fun h => h.trans eq)⟩

/-- Each of the n rows contributes at most one signal colour. Each of the
4n² cells contributes at most five further colours. -/
theorem cap {R : Sites} {n q : ℕ} (h : Exact (board R n) q) : q ≤ n+20*n*n := by
  classical
  obtain ⟨c,p,s,used⟩ := h
  let P := pin (turn R)
  let T := range n ×ˢ range (4*n)
  have count (D : Finset (ℕ × ℕ)) (sub : D ⊆ T) :
      ∃ U : Finset (Fin q), U.card ≤ 5*D.card ∧
        ∀ i k, (i,k) ∈ D → ∀ a b, Edge a b →
          c (loc P i k a) (loc P i k b) = readOut P c i ∨
          c (loc P i k a) (loc P i k b) ∈ U := by
    induction D using Finset.induction_on with
    | empty => exact ⟨∅,by simp,fun _ _ t => (not_mem_empty _ t).elim⟩
    | @insert v D fresh ih =>
      obtain ⟨i,k⟩ := v
      obtain ⟨hi,hk⟩ := mem_product.mp (sub (mem_insert_self (i,k) D))
      have pre (l) (hl : l ≤ k) : box n i l :=
        ⟨mem_range.mp hi,lt_of_le_of_lt hl (mem_range.mp hk)⟩
      obtain ⟨A,ha,one⟩ := extra_colours (P:=P) p s i k pre
      obtain ⟨B,hb,rest⟩ := ih ((subset_insert ..).trans sub)
      refine ⟨A ∪ B,(card_union_le _ _).trans ?_,?_⟩
      · rw [card_insert_of_not_mem fresh]
        omega
      · intro j l t a b e
        rcases mem_insert.mp t with eq|m
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact (one a b e).imp_right (mem_union_left _)
        · exact (rest j l m a b e).imp_right (mem_union_right _)
  obtain ⟨U,hu,inside⟩ := count T (Subset.refl _)
  let S := (range n).image (readOut P c)
  have sub : univ ⊆ S ∪ U := by
    intro t _
    obtain ⟨x,y,e,rfl⟩ := used t
    obtain ⟨i,k,⟨hi,hk⟩,a,b,d,rfl,rfl⟩ := e
    rcases inside i k (mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hk⟩) a b d with eq|m
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr hi,eq.symm⟩)
    · exact mem_union_right _ m
  have hs : S.card ≤ n := card_image_le.trans (card_range _).le
  have le := ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add hs hu)
  simp only [card_univ,Fintype.card_fin,T,card_product,card_range] at le
  exact le.trans (le_of_eq (congrArg (n + ·) (by rw [show (20 : ℕ) = 5*4 by rfl]; ac_rfl)))

end Sharp
