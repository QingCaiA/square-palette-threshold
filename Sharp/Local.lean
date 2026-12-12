import Sharp.Frame

namespace Sharp
variable {A : Sites} {P : Ports} {i k : ℕ} {a b : Fin 10} {x y z w : Node}

def Block (P : Ports) (i k : ℕ) (x y : Node) :=
  ∃ a b, Edge a b ∧ loc P i k a = x ∧ loc P i k b = y

private theorem swapB (h : Block P i k x y) : Block P i k y x := by
  obtain ⟨a,b,d,rfl,rfl⟩ := h
  exact ⟨_,_,rev d,rfl,rfl⟩

private lemma tip (h : (loc P i k a).1 = 9) : a = 9 := by
  unfold loc at h
  split_ifs at h <;> simp only at h <;> omega

private lemma nine {b} (e : Edge 9 b) : b = 0 ∨ b = 8 := by
  fin_cases b <;> revert e <;> decide

private lemma arm (ha : a = 0 ∨ a = 8) (h : G A P (loc P i k a) y)
    (ne : loc P i k 9 ≠ y) :
    Block P i k (loc P i k a) y ∧ y.2 = (i,k+1) := by
  obtain ⟨j,l,_,b,c,e,f,rfl⟩ := h
  rcases meet f with ⟨rfl,rfl,rfl⟩|h|h|h
  · refine ⟨⟨_,_,e,rfl,rfl⟩,?_⟩
    have hn := mt (congrArg (loc P j l)) ne
    have hh : c ≠ 6 ∧ c ≠ 7 := by
      rcases ha with rfl|rfl <;> fin_cases c <;> revert e <;> decide
    simp [loc,Ne.symm hn,hh.1,hh.2]
  all_goals omega

private lemma port_square (h : x.1 = 9)
    (e : G A P x y) (f : G A P y z) (d : G A P z w) (r : G A P w x) (ne : x ≠ z) :
    ∃ i k, A i k ∧ Block P i k x y ∧ Block P i k y z ∧ Block P i k z w ∧ Block P i k w x := by
  obtain ⟨i,k,t,a,b,u,rfl,rfl⟩ := e
  replace h := tip h
  subst a
  obtain ⟨j,l,_,c,p,v,rfl,s⟩ := r
  have hp : p = 9 := tip (congrArg Prod.fst s)
  subst p
  obtain ⟨Y,hy⟩ := arm (nine u) f ne
  obtain ⟨W,hw⟩ := arm (nine (rev v)) (symmG d) (by rwa [s])
  obtain ⟨rfl,hl⟩ := Prod.mk.inj (hy.symm.trans hw)
  cases Nat.succ.inj hl
  exact ⟨i,k,t,⟨_,_,u,rfl,rfl⟩,Y,swapB W,⟨_,_,v,rfl,rfl⟩⟩

private lemma level (h : (loc P i k a).1 ≠ 9) :
    (loc P i k a).2.1 = i ∧
    ((loc P i k a).2.2 = k ∧ (a=6 ∨ a=7) ∨
     (loc P i k a).2.2 = k+1 ∧ a≠6 ∧ a≠7) := by
  unfold loc at *
  split_ifs at * <;> simp_all

private lemma upper (hx : x.1 ≠ 9) (hy : y.1 ≠ 9) (ly : y.2.2 ≤ x.2.2)
    (e : G A P x y) :
    (∃ k, x.2.2 = k+1 ∧ A x.2.1 k ∧ Block P x.2.1 k x y) ∨
    (x = (5,x.2.1,x.2.2) ∧ y = (4,x.2.1,x.2.2) ∨
     x = (4,x.2.1,x.2.2) ∧ y = (5,x.2.1,x.2.2)) := by
  obtain ⟨i,k,t,a,b,u,rfl,rfl⟩ := e
  obtain ⟨ix,hx'⟩ := level hx
  have hy' := (level hy).2
  rw [ix]
  rcases hx' with ⟨hk,ha⟩|⟨hk,_⟩
  · right
    rw [hk]
    have hab : a ≠ b := by rintro rfl; exact ir _ u
    have hb : b=6 ∨ b=7 := by omega
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · contradiction
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · contradiction
  exact Or.inl ⟨k,hk,t,_,_,u,rfl,rfl⟩

private lemma descend (hx : x.1 ≠ 9) (hy : y.1 ≠ 9) (ly : y.2.2 ≤ x.2.2)
    (ix : x.2.1 = i) (lx : x.2.2 = k+1) (e : G A P x y) : Block P i k x y := by
  rcases upper hx hy ly e with ⟨j,lj,_,d⟩|h
  · rw [ix,show j=k by omega] at d
    exact d
  · rw [ix,lx] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨5,4,by decide,rfl,rfl⟩
    · exact ⟨4,5,by decide,rfl,rfl⟩

private lemma high (e : Block P i k x y) (d : Block P i k x w)
    (hy : y.1 ≠ 9) (hw : w.1 ≠ 9) (ne : y ≠ w) :
    y.2 = (i,k+1) ∨ w.2 = (i,k+1) := by
  obtain ⟨a,b,u,rfl,rfl⟩ := e
  obtain ⟨c,f,v,q,rfl⟩ := d
  have eq := loc_inj P i k q
  subst c
  have hn : b ≠ f := mt (congrArg _) ne
  obtain ⟨iy,ly⟩ := level hy
  obtain ⟨iw,lw⟩ := level hw
  rcases ly with ⟨_,hb⟩|⟨h,_⟩
  · rcases lw with ⟨_,hf⟩|⟨h,_⟩
    · have no : ∀ a b f, Edge a b → Edge a f → b ≠ f →
          b = 6 ∨ b = 7 → f = 6 ∨ f = 7 → False := by decide +kernel
      exact (no a b f u v hn hb hf).elim
    · exact Or.inr (Prod.ext iw h)
  exact Or.inl (Prod.ext iy h)

private lemma close (u : Block P i k x y) (v : Block P i k w z)
    (hy : y.1 ≠ 9) (hz : z.1 ≠ 9) (e : G A P y z) : Block P i k y z := by
  obtain ⟨a,b,_,rfl,rfl⟩ := u
  obtain ⟨c,d,_,rfl,rfl⟩ := v
  obtain ⟨iy,ly⟩ := level hy
  obtain ⟨iz,lz⟩ := level hz
  rcases ly with ⟨ey,hb⟩|⟨h,_⟩
  · rcases lz with ⟨ez,hd⟩|⟨h,_⟩
    · have ne : b ≠ d := by rintro rfl; exact (graph A P).1 _ e
      exact ⟨b,d,by rcases hb with rfl|rfl <;> rcases hd with rfl|rfl <;>
        first | contradiction | decide,rfl,rfl⟩
    · exact swapB (descend hz hy (by omega) iz h (symmG e))
  exact descend hy hz (by omega) iy h e
private def Contained (A : Sites) (P : Ports) (x y z w : Node) :=
  ∃ i k, A i k ∧ Block P i k x y ∧ Block P i k y z ∧ Block P i k z w ∧ Block P i k w x

private lemma rot (h : Contained A P y z w x) : Contained A P x y z w := by
  obtain ⟨i,k,t,a,b,c,d⟩ := h
  exact ⟨i,k,t,d,a,b,c⟩

private lemma peak (e : G A P x y) (f : G A P y z) (d : G A P z w) (r : G A P w x)
    (ne : y ≠ w) (hx : x.1 ≠ 9) (hy : y.1 ≠ 9) (hz : z.1 ≠ 9) (hw : w.1 ≠ 9)
    (ly : y.2.2 ≤ x.2.2) (lz : z.2.2 ≤ x.2.2) (lw : w.2.2 ≤ x.2.2) :
    Contained A P x y z w := by
  obtain ⟨k,lk,act⟩ : ∃ k, x.2.2 = k+1 ∧ A x.2.1 k := by
    rcases upper hx hy ly e with ⟨k,h,a,_⟩|h
    · exact ⟨_,h,a⟩
    rcases upper hx hw lw (symmG r) with ⟨k,h,a,_⟩|g
    · exact ⟨_,h,a⟩
    rcases h with ⟨p,q⟩|⟨p,q⟩ <;> rcases g with ⟨u,v⟩|⟨u,v⟩
    · exact (ne (q.trans v.symm)).elim
    · have hh := congrArg Prod.fst (p.symm.trans u)
      simp at hh
    · have hh := congrArg Prod.fst (p.symm.trans u)
      simp at hh
    · exact (ne (q.trans v.symm)).elim
  have Y := descend hx hy ly rfl lk e
  have W := descend hx hw lw rfl lk (symmG r)
  refine ⟨_,k,act,Y,?_⟩
  rcases high Y W hy hw ne with h|h
  · have a := descend hy hz (by rw [show y.2.2=k+1 from congrArg Prod.snd h]; omega) (congrArg Prod.fst h) (congrArg Prod.snd h) f
    exact ⟨a,close a W hz hw d,swapB W⟩
  · have a := descend hw hz (by rw [show w.2.2=k+1 from congrArg Prod.snd h]; omega) (congrArg Prod.fst h) (congrArg Prod.snd h) (symmG d)
    exact ⟨close Y a hy hz f,swapB a,swapB W⟩

theorem local_square (e : G A P x y) (f : G A P y z) (d : G A P z w) (r : G A P w x)
    (nx : x ≠ z) (ny : y ≠ w) :
    ∃ i k, A i k ∧ Block P i k x y ∧ Block P i k y z ∧ Block P i k z w ∧ Block P i k w x := by
  by_cases hx : x.1 = 9
  · exact port_square hx e f d r nx
  by_cases hy : y.1 = 9
  · exact rot (port_square hy f d r e ny)
  by_cases hz : z.1 = 9
  · exact rot (rot (port_square hz d r e f nx.symm))
  by_cases hw : w.1 = 9
  · exact rot (rot (rot (port_square hw r e f d ny.symm)))
  by_cases a : y.2.2 ≤ x.2.2 ∧ z.2.2 ≤ x.2.2 ∧ w.2.2 ≤ x.2.2
  · exact peak e f d r ny hx hy hz hw a.1 a.2.1 a.2.2
  by_cases b : z.2.2 ≤ y.2.2 ∧ w.2.2 ≤ y.2.2 ∧ x.2.2 ≤ y.2.2
  · exact rot (peak f d r e nx.symm hy hz hw hx b.1 b.2.1 b.2.2)
  by_cases c : w.2.2 ≤ z.2.2 ∧ x.2.2 ≤ z.2.2 ∧ y.2.2 ≤ z.2.2
  · exact rot (rot (peak d r e f ny.symm hz hw hx hy c.1 c.2.1 c.2.2))
  exact rot (rot (rot (peak r e f d nx hw hx hy hz (by omega) (by omega) (by omega))))

end Sharp
