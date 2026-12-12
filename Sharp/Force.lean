import Sharp.Base

namespace Sharp

/-- The two rectangles involving the last column already exclude a
two-cycle between the other columns and put the last bottom colour
in the first two entries of the top row. -/
private theorem tight {C : Type} {x y z u v w : C}
    (a : x = w ∨ z = u) (b : y = w ∨ z = v)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (x = v → y ≠ u) ∧ (x = w ∨ y = w) := by
  constructor
  · intro h k
    have zu := a.resolve_left (fun e => hvw (h.symm.trans e))
    have zv := b.resolve_left (fun e => huw (k.symm.trans e))
    exact huv (zu.symm.trans zv)
  · rcases a with h|h
    · exact Or.inl h
    · exact Or.inr (b.resolve_right (fun k => huv (h.symm.trans k)))

theorem cell_relations {V C : Type} {g : V → V → Prop} {c : V → V → C}
    (h : Proper g c) (s : Safe g c) (f : Fin 10 → V)
    (inj : Function.Injective f) (mem : ∀ i j, Edge i j → g (f i) (f j)) :
    c (f 6) (f 7) = c (f 4) (f 5) ∧ c (f 8) (f 9) = c (f 4) (f 5) ∧
    c (f 1) (f 2) = c (f 4) (f 5) ∧ c (f 0) (f 3) = c (f 4) (f 5) ∧
    c (f 2) (f 6) = c (f 1) (f 5) ∧ c (f 5) (f 6) = c (f 2) (f 4) ∧
    c (f 4) (f 7) = c (f 1) (f 5) := by
  let d (i j : Fin 10) := c (f i) (f j)
  have flip (i j) (e : Edge i j) : d i j = d j i := h.sym (mem _ _ e)
  have sep (i j k) (e : Edge i j ∧ Edge i k ∧ j ≠ k) : d i j ≠ d i k :=
    fun eq => e.2.2 (inj (h.inj (mem _ _ e.1) (mem _ _ e.2.1) eq))
  have rect (i j k l) (e : Edge i j ∧ Edge j k ∧ Edge k l ∧ Edge l i ∧ i ≠ k ∧ j ≠ l) :
      d i j = d k l ∨ d i l = d k j := by
    obtain ⟨a,b,p,q,u,v⟩ := e
    rcases s (mem _ _ a) (mem _ _ b) (mem _ _ p) (mem _ _ q)
        (inj.ne u) (inj.ne v) with he|he
    · exact Or.inl he
    · exact Or.inr ((flip l i q).symm.trans (he.symm.trans (flip j k b)))
  -- The two three-column arrays with one extra square each.
  have poles (i j a b u v)
      (e : Edge i j ∧ Edge i a ∧ Edge i b ∧ Edge i u ∧ Edge i v ∧
        Edge j a ∧ Edge j b ∧ Edge j u ∧ Edge u v ∧
        i ≠ j ∧ a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ a ≠ v ∧ b ≠ v ∧ i ≠ u ∧ j ≠ v) :
      (d i a = d j b → d i b ≠ d j a) ∧ d i j = d u v := by
    obtain ⟨ij,ia,ib,iu,iv,ja,jb,ju,uv,hij,hab,hau,hbu,hav,hbv,hiu,hjv⟩ := e
    obtain ⟨ban,copy⟩ := tight
      (rect i a j u ⟨ia,rev ja,ju,rev iu,hij,hau⟩)
      (rect i b j u ⟨ib,rev jb,ju,rev iu,hij,hbu⟩)
      (sep j a b ⟨ja,jb,hab⟩) (sep j a u ⟨ja,ju,hau⟩) (sep j b u ⟨jb,ju,hbu⟩)
    refine ⟨ban,(rect i j u v ⟨ij,ju,uv,rev iv,hiu,hjv⟩).resolve_right ?_⟩
    intro he
    have eq := he.trans (flip u j (rev ju))
    rcases copy with ha|hb
    · exact sep i a v ⟨ia,iv,hav⟩ (ha.trans eq.symm)
    · exact sep i b v ⟨ib,iv,hbv⟩ (hb.trans eq.symm)
  obtain ⟨ban,h45⟩ := poles 1 2 0 3 4 5 (by decide)
  have h89 := (poles 0 3 1 2 8 9 (by decide)).2
  -- The two squares through 12 and 03 cannot both repeat the other pair.
  have h03 : d 1 2 = d 0 3 := by
    rcases rect 1 2 0 3 (by decide) with he|he
    · exact he
    rcases rect 1 2 3 0 (by decide) with hf|hf
    · exact hf.trans (flip 3 0 (by decide))
    exact False.elim (ban (hf.trans (flip 3 2 (by decide))) (he.trans (flip 0 2 (by decide))))
  -- A second copy is obtained by successive exclusions along three squares.
  have h26 : d 1 5 = d 2 6 := by
    have aux := rect 1 2 6 5 (by decide)
    rw [flip 6 5 (by decide),flip 6 2 (by decide),h45,flip 4 5 (by decide)] at aux
    exact aux.resolve_left (sep 5 4 6 (by decide))
  have h56 : d 2 4 = d 5 6 := by
    have aux := rect 2 4 5 6 (by decide)
    rw [← h26,flip 5 4 (by decide),← h45] at aux
    exact aux.resolve_right (sep 1 5 2 (by decide))
  have h67 := rect 4 5 6 7 (by decide)
  rw [flip 6 5 (by decide),← h56,flip 2 4 (by decide)] at h67
  have out := (h67.resolve_right (sep 4 7 2 (by decide))).symm
  have h47 := rect 4 7 6 2 (by decide)
  rw [flip 6 2 (by decide),← h26,out] at h47
  exact ⟨out,h89.symm.trans (h03.symm.trans h45),h45,h03.symm.trans h45,h26.symm,h56.symm,
    h47.resolve_right (sep 4 2 5 (by decide))⟩

/-- Both outputs of the cell copy the input, regardless of palette size. -/
theorem force {V C : Type} {g : V → V → Prop} {c : V → V → C}
    (h : Proper g c) (s : Safe g c) (f : Fin 10 → V)
    (inj : Function.Injective f) (mem : ∀ i j, Edge i j → g (f i) (f j)) :
    c (f 6) (f 7) = c (f 4) (f 5) ∧ c (f 8) (f 9) = c (f 4) (f 5) := by
  have t := cell_relations h s f inj mem
  exact ⟨t.1,t.2.1⟩

theorem sorted_edges : ∀ i j, Edge i j → i < j →
    (i = 0 ∧ j = 1) ∨
    (i = 0 ∧ j = 2) ∨
    (i = 0 ∧ j = 3) ∨
    (i = 0 ∧ j = 8) ∨
    (i = 0 ∧ j = 9) ∨
    (i = 1 ∧ j = 2) ∨
    (i = 1 ∧ j = 3) ∨
    (i = 1 ∧ j = 4) ∨
    (i = 1 ∧ j = 5) ∨
    (i = 2 ∧ j = 3) ∨
    (i = 2 ∧ j = 4) ∨
    (i = 2 ∧ j = 6) ∨
    (i = 3 ∧ j = 8) ∨
    (i = 4 ∧ j = 5) ∨
    (i = 4 ∧ j = 7) ∨
    (i = 5 ∧ j = 6) ∨
    (i = 6 ∧ j = 7) ∨
    (i = 8 ∧ j = 9) := by decide +kernel

open Finset

/-- Besides the repeated signal, one cell needs at most five other
colours in any proper square-avoiding colouring. -/
theorem six {C : Type} (c : Fin 10 → Fin 10 → C) (p : Proper Edge c) (s : Safe Edge c) :
    ∃ U : Finset C, U.card ≤ 5 ∧ ∀ i j, Edge i j → c i j = c 4 5 ∨ c i j ∈ U := by
  classical
  obtain ⟨e67,e89,e12,e03,e26,e56,e47⟩ :=
    cell_relations p s id Function.injective_id (fun _ _ h => h)
  let U : Finset C := {c 1 0,c 1 3,c 1 4} ∪ {c 1 5,c 0 9}
  have capture (i j a b u : Fin 10)
      (e : Edge i a ∧ Edge i b ∧ Edge i u ∧ Edge j a ∧ Edge j b ∧ Edge j u ∧
        i ≠ j ∧ a ≠ b ∧ a ≠ u ∧ b ≠ u)
      (ha : c i a ∈ U) (hb : c i b ∈ U) : c j u ∈ U := by
    obtain ⟨ia,ib,iu,ja,jb,ju,ij,ab,au,bu⟩ := e
    have m := s ia (rev ja) ju (rev iu) ij au
    have n := s ib (rev jb) ju (rev iu) ij bu
    rw [p.sym (rev ja),p.sym (rev iu)] at m
    rw [p.sym (rev jb),p.sym (rev iu)] at n
    rcases m with e|e
    · exact e ▸ ha
    rcases n with f|f
    · exact f ▸ hb
    exact (ab (p.inj ja jb (e.trans f.symm))).elim
  have flip (i j : Fin 10) (e : Edge i j) (hi : c i j ∈ U) : c j i ∈ U := p.sym e ▸ hi
  have a : c 1 0 ∈ U := by simp [U]
  have b : c 1 3 ∈ U := by simp [U]
  have d : c 1 4 ∈ U := by simp [U]
  have t : c 1 5 ∈ U := by simp [U]
  have u : c 0 9 ∈ U := by simp [U]
  have f := capture 1 2 3 4 0 (by decide) b d
  have g := capture 1 2 0 4 3 (by decide) a d
  have h := capture 1 2 0 3 4 (by decide) a b
  have A := flip 1 0 (by decide) a
  have F := flip 2 0 (by decide) f
  have r := capture 0 3 1 2 8 (by decide) A F
  have w := capture 3 0 1 2 8 (by decide)
    (flip 1 3 (by decide) b) (flip 2 3 (by decide) g)
  have up (i j : Fin 10) (e : Edge i j) (lt : i < j) : c i j = c 4 5 ∨ c i j ∈ U := by
    rcases sorted_edges i j e lt with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr A
    · exact .inr F
    · exact .inl e03
    · exact .inr w
    · exact .inr u
    · exact .inl e12
    · exact .inr b
    · exact .inr d
    · exact .inr t
    · exact .inr g
    · exact .inr h
    · exact .inr (e26.symm ▸ t)
    · exact .inr r
    · exact .inl rfl
    · exact .inr (e47.symm ▸ t)
    · exact .inr (e56.symm ▸ h)
    · exact .inl e67
    · exact .inl e89
  refine ⟨U,(card_union_le _ _).trans (Nat.add_le_add card_le_three card_le_two),?_⟩
  intro i j e
  rcases lt_trichotomy i j with ij|rfl|ji
  · exact up i j e ij
  · exact (ir _ e).elim
  · rw [p.sym e]
    exact up j i (rev e) ji

end Sharp
