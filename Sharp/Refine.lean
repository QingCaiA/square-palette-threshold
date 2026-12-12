import Sharp.Transfer

namespace Sharp
variable {P : Ports} {A : Sites} {C : Type} {c : Node → Node → C}

/-- A one-block tag computable from the actual edge, invariant at seams. -/
noncomputable def tag (x y : Node) : Node :=
  let u := min x.1 y.1
  let v := max x.1 y.1
  let i := if x.1 = 9 then y.2.1 else x.2.1
  let k := if x.1 = 9 then y.2.2 else if y.1 = 9 then x.2.2 else max x.2.2 y.2.2
  if 10*u+v = 9 then (1,i,k) else if 10*u+v ∈ [3,12,45,89] then (0,i,0) else (2,i,k)

noncomputable def stamp (i k d : ℕ) : Node := (d,i,if d = 0 then 0 else k+1)

theorem marked (P : Ports) (i k : ℕ) (x y : Fin 10) (e : Edge x y) :
    tag (loc P i k x) (loc P i k y) = stamp i k (kind x y) ∧
    tag (loc P i k y) (loc P i k x) = stamp i k (kind y x) := by
  have one (a b : Fin 10) (ed : Edge a b) (lt : a < b) :
      tag (loc P i k a) (loc P i k b) = stamp i k (kind a b) ∧
      tag (loc P i k b) (loc P i k a) = stamp i k (kind b a) := by
    rcases sorted_edges a b ed lt with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      first
      | exact ⟨rfl,rfl⟩
      | change (2,i,max (k+1) k) = ((2,i,k+1) : Node) ∧ (2,i,max k (k+1)) = ((2,i,k+1) : Node)
        simp
      | change (2,i,max (k+1) (k+1)) = ((2,i,k+1) : Node) ∧ (2,i,max (k+1) (k+1)) = ((2,i,k+1) : Node)
        simp
  rcases lt_trichotomy x y with h|rfl|h
  · exact one x y e h
  · exact (ir _ e).elim
  exact (one y x (rev e) h).symm

noncomputable def splitColour (c : Node → Node → C) (x y : Node) := (c x y,tag x y)

theorem split_proper (p : Proper (G A P) c) : Proper (G A P) (splitColour c) := by
  refine ⟨?_,fun e d h => p.inj e d (congrArg Prod.fst h)⟩
  rintro _ _ ⟨i,k,h,x,y,e,rfl,rfl⟩
  obtain ⟨a,b⟩ := marked P i k x y e
  have eq : kind x y = kind y x := by unfold kind; rw [min_comm,max_comm]
  exact Prod.ext (p.sym (cell h e)) (a.trans ((congrArg (stamp i k) eq).trans b.symm))

theorem split_safe {F : Map5 C} {B : Flag} (mat : Matches A P F B (fun _ _ => false) c) :
    Safe (G A P) (splitColour c) := by
  intro x y z w a b d e nx ny
  obtain ⟨i,k,t,⟨p,q,u,rfl,rfl⟩,⟨q',r,v,eq,rfl⟩,⟨r',s,h,er,rfl⟩,
    ⟨s',p',g,es,ep⟩⟩ := local_square a b d e nx ny
  have inj := loc_inj P i k
  cases inj eq
  cases inj er
  cases inj es
  cases inj ep
  unfold splitColour
  rw [mat t u,mat t v,mat t h,mat t g,(marked P i k _ _ u).1,(marked P i k _ _ v).1,
    (marked P i k _ _ h).1,(marked P i k _ _ g).1]
  let f := fun x : Fin 5 × ℕ => (F i k x.1,stamp i k x.2)
  exact ((marked_safe k (B i k)) u v h g (mt (congrArg _) nx) (mt (congrArg _) ny)).imp
    (congrArg f) (congrArg f)

end Sharp
