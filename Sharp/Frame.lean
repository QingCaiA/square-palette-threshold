import Sharp.Base
namespace Sharp
open Finset

abbrev Node := ℕ × ℕ × ℕ
abbrev Sites := ℕ → ℕ → Prop
abbrev Ports := ℕ → ℕ → ℕ × ℕ

/-- 6 and 7 are inputs, 4 and 5 outputs. Only 9 is identified across chains. -/
noncomputable def loc (P : Ports) (i k : ℕ) (a : Fin 10) : Node :=
  if a = 9 then (9,P i k) else
  if a = 6 then (5,i,k) else
  if a = 7 then (4,i,k) else (a.val,i,k+1)

def G (A : Sites) (P : Ports) (x y : Node) :=
  ∃ i k, A i k ∧ ∃ a b, Edge a b ∧ loc P i k a = x ∧ loc P i k b = y

variable {A : Sites} {P : Ports} {i j k l : ℕ} {a b : Fin 10} {x y : Node}

theorem cell (h : A i k) (e : Edge a b) : G A P (loc P i k a) (loc P i k b) :=
  ⟨_,_,h,_,_,e,rfl,rfl⟩

theorem meet (h : loc P i k a = loc P j l b) :
    (i=j ∧ k=l ∧ a=b) ∨ (a=9 ∧ b=9 ∧ P i k = P j l) ∨
    (i=j ∧ l=k+1 ∧ (a=4 ∧ b=7 ∨ a=5 ∧ b=6)) ∨
    (i=j ∧ k=l+1 ∧ (a=7 ∧ b=4 ∨ a=6 ∧ b=5)) := by
  unfold loc at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> try omega
  exact Or.inr (Or.inl ⟨by assumption,by assumption,h.2⟩)

theorem loc_inj (P : Ports) (i k : ℕ) : Function.Injective (loc P i k) := by
  intro a b h
  rcases meet h with h|h|h|h <;> omega

theorem symmG (e : G A P x y) : G A P y x := by
  obtain ⟨i,k,h,a,b,d,rfl,rfl⟩ := e
  exact cell h (rev d)

theorem graph (A : Sites) (P : Ports) : Simple (G A P) := by
  refine ⟨?_,fun _ _ => symmG⟩
  rintro x ⟨i,k,h,a,b,d,rfl,e⟩
  have := loc_inj P i k e
  exact ir a (this ▸ d)

noncomputable def store (P : Ports) (n m : ℕ) : Finset Node :=
  ((range n ×ˢ range m) ×ˢ (univ : Finset (Fin 10))).image
    (fun p => loc P p.1.1 p.1.2 p.2)

theorem finite_graph {n m : ℕ} (bd : ∀ i k, A i k → i < n ∧ k < m) (P : Ports) :
    (store P n m).card ≤ n*m*10 ∧ ∀ x y, G A P x y → x ∈ store P n m ∧ y ∈ store P n m := by
  have incl (x y) (e : G A P x y) : x ∈ store P n m := by
    obtain ⟨i,k,h,a,b,_,rfl,rfl⟩ := e
    obtain ⟨hi,hk⟩ := bd _ _ h
    exact mem_image.mpr ⟨((i,k),a),by simp [hi,hk],rfl⟩
  refine ⟨?_,fun x y e => ⟨incl x y e,incl y x (symmG e)⟩⟩
  unfold store
  exact card_image_le.trans (by simp)

end Sharp
