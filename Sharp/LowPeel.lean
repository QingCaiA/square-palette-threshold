import Sharp.LowBase

open Finset
namespace Low
variable {V : Type} {g : V → V → Prop} {x y z w : V}

theorem by_size [Fintype V] (g : V → V → Prop) (h : Subcubic g)
    (P : (V → V → Prop) → Prop)
    (step : ∀ r, Subcubic r → (∀ t : V → V → Prop, (∀ x y, t x y → r x y) →
      (∀ x y, t x y → t y x) → (∃ x y, r x y ∧ ¬t x y) → P t) → P r) : P g := by
  classical
  let E := fun r : V → V → Prop => (univ : Finset (V × V)).filter (fun p => r p.1 p.2)
  have mem (r : V → V → Prop) (a b : V) : (a,b) ∈ E r ↔ r a b := by simp [E]
  suffices aux : ∀ d : ℕ, ∀ r, (E r).card = d → Subcubic r → P r from
    aux _ _ rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r hr sr
    apply step _ sr
    rintro t sub rev ⟨u,v,e,miss⟩
    have lt : E t ⊂ E r := by
      refine ⟨?_,fun back => miss ((mem t u v).mp (back ((mem r u v).mpr e)))⟩
      rintro ⟨a,b⟩ ab
      exact (mem r a b).mpr (sub _ _ ((mem t a b).mp ab))
    exact ih _ (hr ▸ card_lt_card lt) t rfl
      ⟨fun a i => sr.irr a (sub _ _ i),fun i => rev _ _ i,
        fun a T ht => sr.deg a T (fun b hb => sub _ _ (ht _ hb))⟩

structure Legal {q : ℕ} (g : V → V → Prop) (c : V → V → Fin q) : Prop where
  sym : ∀ {x y}, g x y → c x y = c y x
  inj : ∀ {x y z}, g x y → g x z → c x y = c x z → y = z

noncomputable def Bound (g : V → V → Prop) (m : ℕ) :=
  ∀ x (T : Finset V), (∀ y ∈ T, g x y) → T.card ≤ m

private noncomputable def mark (x y a b : V) :=
  a = x ∧ b = y ∨ a = y ∧ b = x

private theorem flip {a b} (e : mark x y a b) : mark x y b a := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩

private noncomputable def trim (g : V → V → Prop) (x y a b : V) :=
  g a b ∧ ¬mark x y a b

private theorem reverse (h : Subcubic g) (x y a b) (e : trim g x y a b) : trim g x y b a :=
  ⟨h.rev e.1,fun t => e.2 (flip t)⟩

private theorem reserve [Fintype V] {m q : ℕ} (h : Bound g (m+1)) (c : V → V → Fin q)
    (e : g x y) : ∃ S : Finset (Fin q), S.card ≤ m ∧ ∀ u, g x u → u ≠ y → c x u ∈ S := by
  classical
  let T := univ.filter (g x)
  have le : T.card ≤ m+1 := h _ _ fun _ a => (mem_filter.mp a).2
  have mem : y ∈ T := mem_filter.mpr ⟨mem_univ _,e⟩
  refine ⟨(T.erase y).image (c x),card_image_le.trans ?_,?_⟩
  · rw [card_erase_of_mem mem]
    omega
  · intro u gu nu
    exact mem_image_of_mem _ (mem_erase.mpr ⟨nu,mem_filter.mpr ⟨mem_univ _,gu⟩⟩)

/-- Greedy extension, used with (m,q) equal to (2,5) and (1,3). -/
private theorem splice [Fintype V] {m q : ℕ} (h : Subcubic g) (bnd : Bound g (m+1))
    (hq : 2*m < q) (e : g x y) {c : V → V → Fin q} (hc : Legal (trim g x y) c) :
    ∃ f : V → V → Fin q, Legal g f ∧ ∀ a b, trim g x y a b → f a b = c a b := by
  classical
  obtain ⟨A,ha,ha'⟩ := reserve bnd c e
  obtain ⟨B,hb,hb'⟩ := reserve bnd c (h.rev e)
  obtain ⟨k,hk⟩ : ∃ k, k ∉ A ∪ B := by
    apply Classical.byContradiction
    intro hn
    have all : univ ⊆ A ∪ B := fun k _ => Classical.byContradiction fun t => hn ⟨k,t⟩
    have le := (card_le_card all).trans (card_union_le A B)
    simp only [card_univ,Fintype.card_fin] at le
    omega
  have hit {a b d} (p : mark x y a b) (ad : g a d) (nd : ¬mark x y a d) : k ≠ c a d := by
    intro eq
    apply hk
    rw [eq]
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem_union_left _ (ha' d ad (fun t => nd (.inl ⟨rfl,t⟩)))
    · exact mem_union_right _ (hb' d ad (fun t => nd (.inr ⟨rfl,t⟩)))
  let f := fun a b => if mark x y a b then k else c a b
  refine ⟨f,⟨?_,?_⟩,fun _ _ t => if_neg t.2⟩
  · intro a b ab
    by_cases ha : mark x y a b
    · simp only [f,if_pos ha,if_pos (flip ha)]
    · simp only [f,if_neg ha,if_neg (show ¬mark x y b a from fun u => ha (flip u))]
      exact hc.sym ⟨ab,ha⟩
  · intro a b d ab ad eq
    by_cases u : mark x y a b <;> by_cases v : mark x y a d
    · have ne := h.sep e
      rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [mark,ne,ne.symm] at v <;> exact v.symm
    · simp only [f,if_pos u,if_neg v] at eq
      exact (hit u ad v eq).elim
    · simp only [f,if_neg u,if_pos v] at eq
      exact (hit v ab u eq.symm).elim
    · simp only [f,if_neg u,if_neg v] at eq
      exact hc.inj ⟨ab,u⟩ ⟨ad,v⟩ eq

theorem greedy [Fintype V] (h : Subcubic g) (bd : Bound g 2) :
    ∃ c : V → V → Fin 3, Legal g c := by
  suffices aux : Bound g 2 → ∃ c : V → V → Fin 3, Legal g c from aux bd
  apply by_size g h (fun r => Bound r 2 → ∃ c : V → V → Fin 3, Legal r c)
  intro r hr ih d
  by_cases ed : ∃ a b, r a b
  · obtain ⟨a,b,e⟩ := ed
    obtain ⟨c,hc⟩ := ih (trim r a b) (fun _ _ t => t.1) (reverse hr a b)
      ⟨a,b,e,fun t => t.2 (.inl ⟨rfl,rfl⟩)⟩ (fun t T ht => d t T fun s u => (ht s u).1)
    obtain ⟨f,hf,_⟩ := splice (m:=1) hr d (by decide) e hc
    exact ⟨f,hf⟩
  · exact ⟨fun _ _ => 0,fun _ => rfl,fun e => (ed ⟨_,_,e⟩).elim⟩

theorem isolated [Fintype V] (h : Subcubic g) (ih : Smaller g) (e : g x y)
    (miss : ¬ ∃ z w, Quad g x y z w) : Colors g := by
  obtain ⟨c,hc⟩ := ih (trim g x y) (fun _ _ t => t.1) (reverse h x y)
    ⟨x,y,e,fun t => t.2 (.inl ⟨rfl,rfl⟩)⟩
  obtain ⟨f,hf,keep⟩ := splice (m:=2) (q:=5) (c:=c) h h.deg (by decide) e ⟨hc.sym,hc.inj⟩
  have old {a b d u} (p : Quad g a b d u) : trim g x y a b := by
    refine ⟨p.a,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact miss ⟨_,_,p⟩
    · exact miss ⟨_,_,p.flip h⟩
  refine ⟨f,hf.sym,hf.inj,?_⟩
  intro a b d u p
  rw [keep _ _ (old p),keep _ _ (old p.rot),keep _ _ (old p.rot.rot),keep _ _ (old p.rot.rot.rot)]
  exact hc.sq ⟨old p,old p.rot,old p.rot.rot,old p.rot.rot.rot,p.e,p.f⟩

end Low
