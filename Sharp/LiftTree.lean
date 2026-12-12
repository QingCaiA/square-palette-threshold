import Sharp.Base

namespace Sharp.Lift

open Finset

abbrev Slot (k : ℕ) := Fin (k+4)
abbrev Branch (V : Type) (k : ℕ) := V × List (Slot k)

variable {V C : Type} {k : ℕ} {g : V → V → Prop} {S : Finset V}

noncomputable def root (k : ℕ) (v : V) : Branch V k := (v,[])

noncomputable def kid (x : Branch V k) (i : Slot k) : Branch V k := (x.1, i :: x.2)

noncomputable def depth (x : Branch V k) := x.2.length

def Tree (g : V → V → Prop) (S : Finset V) (k : ℕ) (x y : Branch V k) :=
  (∃ a b, x = root k a ∧ y = root k b ∧ g a b) ∨
  (∃ i, y = kid x i ∧ x.1 ∈ S ∧ depth x ≤ k) ∨
  (∃ i, x = kid y i ∧ y.1 ∈ S ∧ depth y ≤ k)

theorem root_inj : Function.Injective (root (V:=V) k) := fun _ _ h => congrArg Prod.fst h

theorem core {a b : V} (e : g a b) : Tree g S k (root k a) (root k b) :=
  Or.inl ⟨_,_,rfl,rfl,e⟩

theorem child {x : Branch V k} (hx : x.1 ∈ S) (hd : depth x ≤ k) (i : Slot k) :
    Tree g S k x (kid x i) := Or.inr (Or.inl ⟨i,rfl,hx,hd⟩)

theorem kid_inj {x y : Branch V k} {i j : Slot k} (e : kid x i = kid y j) :
    x = y ∧ i = j := by
  simp only [kid,Prod.mk.injEq,List.cons.injEq] at e
  exact ⟨Prod.ext e.1 e.2.2,e.2.1⟩

theorem deeper (x : Branch V k) (i) : depth (kid x i) = depth x + 1 := rfl

theorem tree_simple (sg : Simple g) : Simple (Tree g S k) := by
  constructor
  · rintro x (⟨a,b,rfl,h,e⟩ | ⟨i,h,_⟩ | ⟨i,h,_⟩)
    · exact sg.1 b (root_inj h ▸ e)
    all_goals
      have he := congrArg depth h
      rw [deeper] at he
      omega
  · rintro x y (⟨a,b,rfl,rfl,e⟩ | e | e)
    · exact core (sg.2 a b e)
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl e)

theorem at_root {a : V} {y : Branch V k} (e : Tree g S k (root k a) y) :
    (∃ b, y = root k b ∧ g a b) ∨ ∃ i, y = kid (root k a) i := by
  rcases e with ⟨u,b,h,rfl,e⟩|⟨i,rfl,_⟩|⟨i,h,_⟩
  · exact Or.inl ⟨b,rfl,(root_inj h).symm ▸ e⟩
  · exact Or.inr ⟨_,rfl⟩
  · simp [root,kid] at h

theorem at_kid {x y : Branch V k} {i} (e : Tree g S k (kid x i) y) :
    y = x ∨ ∃ j, y = kid (kid x i) j := by
  rcases e with ⟨u,b,h,_⟩|⟨j,rfl,_⟩|⟨j,h,_⟩
  · simp [root,kid] at h
  · exact Or.inr ⟨_,rfl⟩
  · exact Or.inl (kid_inj h).1.symm

theorem base_edge {a b : V} (e : Tree g S k (root k a) (root k b)) : g a b := by
  rcases at_root e with ⟨b',h,e⟩|⟨i,h⟩
  · exact (root_inj h).symm ▸ e
  · simp [root,kid] at h

private theorem peak {x y z : Branch V k} (e : Tree g S k x y) (f : Tree g S k x z)
    (h : y ≠ z) (ly : depth y ≤ depth x) (lz : depth z ≤ depth x) : depth x = 0 := by
  rcases x with ⟨a,_|⟨i,xs⟩⟩
  · rfl
  let v : Branch V k := (a,xs)
  have back : ∀ t, Tree g S k (kid v i) t → depth t ≤ depth (kid v i) → t = v := by
    intro t ht hd
    rcases at_kid ht with he|⟨j,rfl⟩
    · exact he
    rw [deeper (kid v i)] at hd
    omega
  exact False.elim (h ((back y e ly).trans (back z f lz).symm))

private theorem at_zero (x : Branch V k) (h : depth x = 0) : ∃ a, x = root k a := by
  exact ⟨x.1,Prod.ext rfl (List.length_eq_zero_iff.mp h)⟩

theorem tree_safe {c : Branch V k → Branch V k → C} (sg : Simple g)
    (hs : Safe g (fun x y => c (root k x) (root k y))) : Safe (Tree g S k) c := by
  intro x y z w a b d e xz yw
  have sy := (tree_simple (S:=S) (k:=k) sg).2
  have h1 := peak a (sy _ _ e) yw
  have h2 := peak b (sy _ _ a) xz.symm
  have h3 := peak d (sy _ _ b) yw.symm
  have h4 := peak e (sy _ _ d) xz
  have h0 : depth x = 0 ∧ depth y = 0 ∧ depth z = 0 ∧ depth w = 0 := by omega
  obtain ⟨i,rfl⟩ := at_zero x h0.1
  obtain ⟨j,rfl⟩ := at_zero y h0.2.1
  obtain ⟨l,rfl⟩ := at_zero z h0.2.2.1
  obtain ⟨m,rfl⟩ := at_zero w h0.2.2.2
  exact hs (base_edge a) (base_edge b) (base_edge d) (base_edge e)
    (fun q => xz (congrArg _ q)) (fun q => yw (congrArg _ q))

private theorem levels (S : Finset V) (k t : ℕ) :
    ∃ F : Finset (Branch V k), ∀ x, x.1 ∈ S → depth x ≤ t → x ∈ F := by
  classical
  induction t with
  | zero =>
    refine ⟨S.image (root k),fun x hx hd => mem_image.mpr ?_⟩
    obtain ⟨a,rfl⟩ := at_zero x (by omega)
    exact ⟨a,hx,rfl⟩
  | succ t ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨F ∪ (F ×ˢ univ).image (fun p => kid p.1 p.2),?_⟩
    rintro ⟨a,_|⟨i,xs⟩⟩ hx hd
    · exact mem_union_left _ (hF _ hx (Nat.zero_le t))
    · change xs.length + 1 ≤ t + 1 at hd
      exact mem_union_right _ (mem_image.mpr ⟨((a,xs),i),
        mem_product.mpr ⟨hF _ hx (Nat.le_of_succ_le_succ hd),mem_univ _⟩,rfl⟩)

theorem tree_finite (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S) (k : ℕ) :
    ∃ F : Finset (Branch V k), ∀ x y, Tree g S k x y → x ∈ F ∧ y ∈ F := by
  obtain ⟨F,hF⟩ := levels S k (k+1)
  refine ⟨F,?_⟩
  rintro x y (⟨a,b,rfl,rfl,e⟩|⟨i,rfl,h,h'⟩|⟨i,rfl,h,h'⟩)
  · exact ⟨hF _ (sp _ _ e).1 (Nat.zero_le _),hF _ (sp _ _ e).2 (Nat.zero_le _)⟩
  · exact ⟨hF _ h (by omega),hF _ h (Nat.succ_le_succ h')⟩
  · exact ⟨hF _ h (Nat.succ_le_succ h'),hF _ h (by omega)⟩

end Sharp.Lift
