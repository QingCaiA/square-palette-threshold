import Sharp.LiftTree

namespace Sharp.Lift
variable {T V C : Type} {k m q : ℕ} {t : List (T × T)}
  {g : V → V → Prop} {c : V → V → C}

/-- Each edge of a target is recorded once, with an arbitrary orientation. -/
noncomputable def ring : List (Fin 4 × Fin 4) := [(0,1),(1,2),(2,3),(3,0)]

noncomputable def attach (t : List (T × T)) (a : T) : List (Option T × Option T) :=
  (some a,none) :: t.map (fun e => (some e.1,some e.2))

/-- Exact generating operations for the targets, with k added leaves. -/
inductive Sprout : {T : Type} → List (T × T) → ℕ → Prop where
  | base : Sprout ring 0
  | add {T : Type} {t : List (T × T)} {m : ℕ} (h : Sprout t m) (a : T) :
      Sprout (attach t a) (m+1)

noncomputable def colours (t : List (T × T)) (f : T → V) (c : V → V → C) :=
  t.map (fun e => c (f e.1) (f e.2))

def CopyOn (t : List (T × T)) (g : V → V → Prop) (c : V → V → C) (f : T → V) :=
  Function.Injective f ∧ (∀ e ∈ t, g (f e.1) (f e.2)) ∧ (colours t f c).Nodup

def Rainbow (t : List (T × T)) (g : V → V → Prop) (c : V → V → C) :=
  ∃ f : T → V, CopyOn t g c f

def FreeOf (t : List (T × T)) (g : V → V → Prop) (q : ℕ) :=
  ∃ c : V → V → Fin q, Proper g c ∧ ¬ Rainbow t g c

def ForcesOf (t : List (T × T)) (g : V → V → Prop) :=
  ∀ (C : Type) (c : V → V → C), Proper g c → Rainbow t g c

theorem size (ht : Sprout t m) : t.length = m + 4 := by
  induction ht with
  | base => rfl
  | add ht a ih => simp [attach,ih]

theorem incident (ht : Sprout t m) : ∀ x, ∃ e ∈ t, e.1 = x ∨ e.2 = x := by
  induction ht with
  | base =>
    intro x
    fin_cases x <;> simp [ring]
  | add ht a ih =>
    rintro (_|x)
    · exact ⟨_,List.mem_cons_self,Or.inr rfl⟩
    obtain ⟨e,he,h⟩ := ih x
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem he),by simpa using h⟩

theorem restrict_leaf {a : T} (h : Rainbow (attach t a) g c) : Rainbow t g c := by
  obtain ⟨f,inj,adj,nd⟩ := h
  refine ⟨fun x => f (some x),inj.comp (Option.some_injective T),?_,?_⟩
  · intro e he
    exact adj _ (List.mem_cons_of_mem _ (List.mem_map_of_mem he))
  · simp only [colours,attach,List.map_cons,List.map_map,List.nodup_cons] at nd
    exact nd.2

theorem safe_avoids (ht : Sprout t m) (s : Safe g c) : ¬ Rainbow t g c := by
  induction ht with
  | add ht a ih => exact fun h => ih (restrict_leaf h)
  | base =>
    rintro ⟨f,inj,adj,nd⟩
    have h := s (adj (0,1) (by decide)) (adj (1,2) (by decide))
      (adj (2,3) (by decide)) (adj (3,0) (by decide))
      (inj.ne (by decide)) (inj.ne (by decide))
    simp only [colours,ring,List.map_cons,List.nodup_cons,List.mem_cons,not_or] at nd
    exact h.elim nd.1.2.1 nd.2.1.2.1

private noncomputable def quad (x y z w : V) (i : Fin 4) : V :=
  if i = 0 then x else if i = 1 then y else if i = 2 then z else w

theorem ring_copy (sg : Simple g) (p : Proper g c) (hn : ¬ Safe g c) : Rainbow ring g c := by
  unfold Safe at hn
  push_neg at hn
  obtain ⟨x,y,z,w,a,b,d,e,xz,yw,h1,h2⟩ := hn
  have sep {u v} (f : g u v) : u ≠ v := fun h => sg.1 v (h ▸ f)
  have diff {u v r} (l : g u v) (j : g v r) (ne : u ≠ r) : c u v ≠ c v r :=
    fun he => ne (p.inj (sg.2 u v l) j ((p.sym l).symm.trans he))
  refine ⟨quad x y z w,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [quad,sep a,(sep a).symm,sep b,(sep b).symm,sep d,(sep d).symm,
        sep e,(sep e).symm,xz,xz.symm,yw,yw.symm]
  · intro l hl
    simp [ring] at hl
    rcases hl with rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact d
    · exact e
  · simp only [colours,ring,List.map_cons,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨diff a b xz,h1,(diff e a yw.symm).symm,List.not_mem_nil⟩,
      ⟨diff b d yw,h2,List.not_mem_nil⟩,
      ⟨diff d e xz.symm,List.not_mem_nil⟩,List.not_mem_nil,List.nodup_nil⟩

/-- The copy grew outwards. Every non-root image vertex uses its parent edge. -/
private def Closed (t : List (T × T)) (f : T → Branch V k) :=
  ∀ z x i, f z = kid x i → ∃ e ∈ t, f e.1 = x ∧ f e.2 = kid x i

private theorem missing (L : List C) (r : Slot k → C) (inj : Function.Injective r)
    (h : L.length < k+4) : ∃ i, r i ∉ L := by
  classical
  by_contra! he
  have hl := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=L.toFinset)
    r (fun i _ => List.mem_toFinset.mpr (he i)) inj.injOn
  have hh := hl.trans L.toFinset_card_le
  simp only [Slot,Finset.card_univ,Fintype.card_fin] at hh
  omega

variable {S : Finset V} {p : Branch V k → Branch V k → C}

private theorem grow (ht : Sprout t m) (hm : m ≤ k) (sg : Simple g)
    (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S) (hp : Proper (Tree g S k) p)
    (hn : ¬ Safe g (fun x y => p (root k x) (root k y))) :
    ∃ f, CopyOn t (Tree g S k) p f ∧ Closed t f ∧
      ∀ z, (f z).1 ∈ S ∧ depth (f z) ≤ m := by
  induction ht with
  | base =>
    have h0 : Proper g (fun x y => p (root k x) (root k y)) :=
      ⟨fun e => hp.sym (core e),fun e d he => root_inj (hp.inj (core e) (core d) he)⟩
    obtain ⟨f,hi,ha,nd⟩ := ring_copy sg h0 hn
    refine ⟨fun x => root k (f x),⟨root_inj.comp hi,fun e he => core (ha e he),nd⟩,?_,?_⟩
    · intro z x i h
      simp [root,kid] at h
    · intro z
      obtain ⟨e,he,hz⟩ := incident .base z
      have h := sp _ _ (ha e he)
      rcases hz with rfl|rfl
      · exact ⟨h.1,le_rfl⟩
      · exact ⟨h.2,le_rfl⟩
  | @add T t m ht a ih =>
    obtain ⟨f,⟨hi,ha,nd⟩,cl,hf⟩ := ih (by omega)
    have arms (i : Slot k) : Tree g S k (f a) (kid (f a) i) :=
      child (hf a).1 ((hf a).2.trans (by omega)) i
    have hlen : (colours t f p).length < k+4 := by
      simp only [colours,List.length_map,size ht]
      omega
    obtain ⟨i,fresh⟩ := missing (colours t f p) (fun i => p (f a) (kid (f a) i))
      (fun j l he => (kid_inj (hp.inj (arms j) (arms l) he)).2) hlen
    have outside (z) : f z ≠ kid (f a) i := by
      intro hz
      obtain ⟨e,he,l,r⟩ := cl z (f a) i hz
      apply fresh
      exact List.mem_map.mpr ⟨e,he,congrArg₂ p l r⟩
    let F (z : Option T) := z.elim (kid (f a) i) f
    refine ⟨F,⟨?_,?_,?_⟩,?_,?_⟩
    · rintro (_|z) (_|y) h
      · rfl
      · exact False.elim (outside y h.symm)
      · exact False.elim (outside z h)
      · exact congrArg some (hi h)
    · intro e he
      rcases List.mem_cons.mp he with rfl|h
      · exact arms i
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
        exact ha d hd
    · simp only [colours,attach,List.map_cons,List.map_map,List.nodup_cons]
      exact ⟨fresh,nd⟩
    · rintro (_|z) x j h
      · exact ⟨_,List.mem_cons_self,(kid_inj h).1,h⟩
      · obtain ⟨e,he,l,r⟩ := cl z x j h
        exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem he),l,r⟩
    · rintro (_|z)
      · exact ⟨(hf a).1,Nat.succ_le_succ (hf a).2⟩
      · exact ⟨(hf z).1,Nat.le_succ_of_le (hf z).2⟩

theorem retract (ht : Sprout t k) (sg : Simple g)
    (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S) (hp : Proper (Tree g S k) p)
    (hn : ¬ Rainbow t (Tree g S k) p) :
    Safe g (fun x y => p (root k x) (root k y)) := by
  by_contra h
  obtain ⟨f,hf,_⟩ := grow ht le_rfl sg sp hp h
  exact hn ⟨f,hf⟩

end Sharp.Lift
