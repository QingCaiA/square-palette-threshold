import Sharp.Local
import Sharp.Table

namespace Sharp
variable {C : Type} {A : Sites} {P : Ports} {i j k l : ℕ} {a b x y : Fin 10}

abbrev Map5 (C : Type) := ℕ → ℕ → Fin 5 → C
abbrev Flag := ℕ → ℕ → Bool

noncomputable def ink (F : Map5 C) (B U : Flag) (i k : ℕ) (a b : Fin 10) :=
  F i k (paint k (B i k) (U i k) a b)

structure Scheme (A : Sites) (P : Ports) (F : Map5 C) (B U : Flag) : Prop where
  inj : ∀ i k, Function.Injective (F i k)
  link : ∀ i k, A i k → A i (k+1) → F i k = F i (k+1) ∧
    (k % 4 = 1 → B i k = B i (k+1))
  diff : ∀ i k j l, A i k → A j l → P i k = P j l → (i ≠ j ∨ k ≠ l) →
    ∀ a b, Edge 9 a → Edge 9 b → ink F B U i k 9 a ≠ ink F B U j l 9 b

variable {F : Map5 C} {B U : Flag}

private lemma fit (s : Scheme A P F B U) (t : A i k) (r : A i (k+1))
    (ab : a=4 ∧ b=7 ∨ a=5 ∧ b=6) (e : Edge a x) (d : Edge b y) :
    ink F B U i k a x = ink F B U i (k+1) b y ↔
    loc P i k x = loc P i (k+1) y := by
  obtain ⟨h,hb⟩ := s.link i k t r
  unfold ink
  rw [← h, (s.inj i k).eq_iff]
  constructor
  · intro eq
    have eb : b = if a=4 then 7 else 6 := by rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    rw [eb] at d eq
    rcases table_fit _ _ _ _ _ hb _ _ _ (by omega) e d eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  · intro he
    have xy : x=4 ∧ y=7 ∨ x=5 ∧ y=6 := by
      have := meet he
      have neu : x ≠ 9 := by
        intro hz
        subst x
        rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> revert e <;> decide
      omega
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (ir 4 e).elim
    · exact (table_seam _ _ _).1.trans
        ((table_seam _ _ _).2.symm.trans ((table_proper _ _ _).sym (show Edge 6 7 by decide)))
    · exact ((table_proper _ _ _).sym (show Edge 5 4 by decide)).trans
        ((table_seam _ _ _).1.trans (table_seam _ _ _).2.symm)
    · exact (ir 5 e).elim

private lemma cons (s : Scheme A P F B U) (t : A i k) (r : A j l)
    (ab : loc P i k a = loc P j l b) (e : Edge a x) (d : Edge b y) :
    ink F B U i k a x = ink F B U j l b y ↔ loc P i k x = loc P j l y := by
  rcases meet ab with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · unfold ink
    rw [(s.inj i k).eq_iff,(loc_inj P i k).eq_iff]
    exact ⟨(table_proper _ _ _).inj e d,congrArg _⟩
  · have near : ∀ p, Edge 9 p → p = 0 ∨ p = 8 := by decide +kernel
    by_cases eq : i=j ∧ k=l
    · obtain ⟨rfl,rfl⟩ := eq
      unfold ink
      rw [(s.inj i k).eq_iff,(loc_inj P i k).eq_iff]
      exact ⟨(table_proper _ _ _).inj e d,congrArg _⟩
    refine iff_of_false (s.diff i k j l t r h (by omega) _ _ e d) ?_
    intro he
    have := meet he
    have := near x e
    have := near y d
    omega
  · exact fit s t r h e d
  · rw [eq_comm,eq_comm (a := loc P i (l+1) x)]
    exact fit s r t (by omega) d e

def Matches (A : Sites) (P : Ports) (F : Map5 C) (B U : Flag) (c : Node → Node → C) :=
  ∀ ⦃i k⦄, A i k → ∀ ⦃a b⦄, Edge a b → c (loc P i k a) (loc P i k b) = ink F B U i k a b

theorem glue (s : Scheme A P F B U) :
    ∃ c, Proper (G A P) c ∧ Matches A P F B U c := by
  classical
  have one (u v : Node) : ∃ t : C, ∀ i k, A i k → ∀ a x, Edge a x →
      loc P i k a = u → loc P i k x = v → t = ink F B U i k a x := by
    by_cases e : G A P u v
    · obtain ⟨i,k,g,a,x,d,rfl,rfl⟩ := e
      exact ⟨_,fun j l r b y e' h1 h2 => (cons s g r h1.symm d e').mpr h2.symm⟩
    exact ⟨F 0 0 0,fun i k g a x d h1 h2 => (e ⟨i,k,g,a,x,d,h1,h2⟩).elim⟩
  let c := fun u v => (one u v).choose
  have mat : Matches A P F B U c :=
    fun i k t a b e => (one _ _).choose_spec i k t a b e rfl rfl
  refine ⟨c,⟨?_,?_⟩,mat⟩
  · rintro _ _ ⟨i,k,t,a,b,d,rfl,rfl⟩
    rw [mat t d,mat t (rev d)]
    exact congrArg (F i k) ((table_proper _ _ _).sym d)
  · rintro _ _ _ ⟨i,k,t,a,x,d,rfl,rfl⟩ ⟨j,l,r,b,y,e,h,rfl⟩ he
    have en := mat r e
    rw [h] at en
    rw [mat t d,en] at he
    exact (cons s t r h.symm d e).mp he

theorem avoid {c : Node → Node → C} (mat : Matches A P F B (fun _ _ => false) c) :
    Safe (G A P) c := by
  intro x y z w a b d e nx ny
  obtain ⟨i,k,t,⟨p,q,u,rfl,rfl⟩,⟨q',r,v,eq,rfl⟩,⟨r',s,h,er,rfl⟩,
    ⟨s',p',g,es,ep⟩⟩ := local_square a b d e nx ny
  have inj := loc_inj P i k
  cases inj eq
  cases inj er
  cases inj es
  cases inj ep
  rw [mat t u,mat t v,mat t h,mat t g]
  exact ((table_safe k (B i k)) u v h g (mt (congrArg _) nx) (mt (congrArg _) ny)).imp
    (congrArg (F i k)) (congrArg (F i k))

end Sharp
