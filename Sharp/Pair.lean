import Sharp.Base

namespace Sharp.Pair

/-- A copy of K₃,₃ with lr deleted. The displayed inequalities are exactly
the opposite-vertex separations needed below. Extra edges are allowed. -/
def Patch {V : Type} (g : V → V → Prop) (l r a b u v : V) : Prop :=
  g l a ∧ g l b ∧ g r u ∧ g r v ∧ g a u ∧ g a v ∧ g b u ∧ g b v ∧
  l ≠ u ∧ l ≠ v ∧ r ≠ a ∧ r ≠ b ∧ a ≠ b ∧ u ≠ v

/-- One terminal colour must occur at the other terminal. Interchanging
a and b gives the two-colour assertion. -/
theorem transfer {V C : Type} {g : V → V → Prop} {c : V → V → C}
    (hg : Simple g) (h : Proper g c) (s : Safe g c) {l r a b u v : V}
    (p : Patch g l r a b u v) : c l a = c r u ∨ c l a = c r v := by
  obtain ⟨la,lb,ru,rv,au,av,bu,bv,lu,lv,ra,rb,ab,uv⟩ := p
  have recT {x y z w : V} (e : g x y) (f : g y z) (d : g w z) (t : g x w)
      (nx : x ≠ z) (ny : y ≠ w) : c x y = c w z ∨ c x w = c y z := by
    rcases s e f (hg.2 _ _ d) (hg.2 _ _ t) nx ny with k|k
    · exact Or.inl (k.trans (h.sym d).symm)
    · exact Or.inr ((h.sym t).trans k.symm)
  have leftU := recT la au bu lb lu ab
  have leftV := recT la av bv lb lv ab
  have right := recT ru (hg.2 _ _ bu) (hg.2 _ _ bv) rv rb uv
  rw [← h.sym bv, ← h.sym bu] at right
  have mid := recT au (hg.2 _ _ bu) (hg.2 _ _ bv) av ab uv
  rw [← h.sym bv, ← h.sym bu] at mid
  rcases mid with e|e
  · have x := leftU.resolve_right (fun q => lv (h.inj (hg.2 _ _ lb) bv
        ((h.sym lb).symm.trans (q.trans e))))
    have y := right.resolve_left (fun q => ra (h.inj (hg.2 _ _ ru) (hg.2 _ _ au)
        ((h.sym ru).symm.trans ((q.trans e.symm).trans (h.sym au)))))
    exact Or.inr (x.trans y.symm)
  · have x := leftV.resolve_right (fun q => lu (h.inj (hg.2 _ _ lb) bu
        ((h.sym lb).symm.trans (q.trans e))))
    have y := right.resolve_right (fun q => ra (h.inj (hg.2 _ _ rv) (hg.2 _ _ av)
        ((h.sym rv).symm.trans ((q.trans e.symm).trans (h.sym av)))))
    exact Or.inl (x.trans y.symm)

abbrev Vertex := Fin 15

/-- The old vertices are 0,1,2. In block i the new vertices at the
tail are 3+2i, 4+2i and those at the head are 9+2i, 10+2i. -/
noncomputable def adj (x y : Vertex) : Prop :=
  let a := min x.val y.val
  let b := max x.val y.val
  (a < 3 ∧ 3 ≤ b ∧ b < 9 ∧ a = (b-3)/2) ∨
  (a < 3 ∧ 9 ≤ b ∧ a = ((b-9)/2+1)%3) ∨
  (3 ≤ a ∧ a < 9 ∧ 9 ≤ b ∧ (a-3)/2 = (b-9)/2)

noncomputable instance (x y : Vertex) : Decidable (adj x y) := by
  unfold adj
  dsimp only
  infer_instance

private noncomputable def normal (x y : Vertex) : Fin 4 :=
  let a := min x.val y.val
  let b := max x.val y.val
  if a < 3 then
    if b < 9 then if b%2 = 1 then 0 else 1
    else if b%2 = 1 then 2 else 3
  else if a%2 = 1 then if b%2 = 1 then 1 else 2
  else if b%2 = 1 then 3 else 0

private noncomputable def paint (x y : Vertex) : Fin 6 :=
  let a := min x.val y.val
  let b := max x.val y.val
  let k := (b-3)%6/2
  let d := if a < 3 then (b-3)%2 else if a%2 ≠ b%2 then 2 else a%2
  ⟨(2*k+d)%6, Nat.mod_lt _ (by decide)⟩

theorem simple : Simple adj := by
  constructor <;> decide +kernel

set_option maxHeartbeats 1000000 in
private theorem normal_proper : Proper adj normal := by
  have hs : ∀ x y, adj x y → normal x y = normal y x := by decide +kernel
  have hi : ∀ x y, adj x y → ∀ z, adj x z → normal x y = normal x z → y = z := by
    decide +kernel
  exact ⟨fun {x y} e => hs x y e, fun {x y z} e f => hi x y e z f⟩

set_option maxHeartbeats 1000000 in
private theorem paint_proper : Proper adj paint := by
  have hs : ∀ x y, adj x y → paint x y = paint y x := by decide +kernel
  have hi : ∀ x y, adj x y → ∀ z, adj x z → paint x y = paint x z → y = z := by
    decide +kernel
  exact ⟨fun {x y} e => hs x y e, fun {x y z} e f => hi x y e z f⟩

set_option maxHeartbeats 2000000 in
private theorem paint_safe : Safe adj paint := by
  have hs : ∀ x y, adj x y → ∀ z, adj y z → ∀ w, adj z w → adj w x →
      x ≠ z → y ≠ w → paint x y = paint z w ∨ paint y z = paint w x := by
    decide +kernel
  exact fun {x y z w} e f => hs x y e z f w

private noncomputable def star (j : Fin 4) : Vertex :=
  if j = 0 then 3 else if j = 1 then 4 else if j = 2 then 13 else 14

private theorem star_inj : Function.Injective star := by
  have hh : ∀ i j, star i = star j → i = j := by decide
  exact fun {i j} => hh i j

private theorem star_mem : ∀ i, adj 0 (star i) := by decide

theorem degree : Degree adj 4 := by
  constructor
  · intro x s hs
    let f : ↥s → Fin 4 := fun y => normal x y.val
    have hf : Function.Injective f := fun a b eq =>
      Subtype.ext (normal_proper.inj (hs _ a.property) (hs _ b.property) eq)
    simpa using Fintype.card_le_of_injective f hf
  · refine ⟨0,Finset.univ.image star,?_,?_⟩
    · intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact star_mem i
    · rw [Finset.card_image_of_injective _ star_inj]
      simp

theorem index : Index adj 4 := by
  refine ⟨⟨normal,normal_proper⟩,?_⟩
  intro q c h
  have hi : Function.Injective (fun i => c 0 (star i)) :=
    fun i j e => star_inj (h.inj (star_mem i) (star_mem j) e)
  simpa using Fintype.card_le_of_injective _ hi

private noncomputable def L (i : Fin 6) : Vertex := ⟨i.val / 2, by omega⟩
private noncomputable def R (i : Fin 6) : Vertex := ⟨(i.val / 2 + 1) % 3, by omega⟩
private noncomputable def A (i : Fin 6) : Vertex := ⟨3 + i.val, by omega⟩
private noncomputable def B (i : Fin 6) : Vertex :=
  ⟨3 + 2 * (i.val / 2) + (1 - i.val % 2), by omega⟩
private noncomputable def U (i : Fin 6) : Vertex := ⟨9 + 2 * (i.val / 2), by omega⟩
private noncomputable def W (i : Fin 6) : Vertex := ⟨10 + 2 * (i.val / 2), by omega⟩

private theorem has_patch : ∀ i, Patch adj (L i) (R i) (A i) (B i) (U i) (W i) := by
  unfold Patch
  decide +kernel

private noncomputable def incidence (i : Fin 6) (x y : Vertex) :=
  (x = L i ∧ y = A i) ∨ (x = R i ∧ (y = U i ∨ y = W i))

private theorem adjacent : ∀ i x y, incidence i x y → adj x y := by
  unfold incidence
  decide +kernel

private theorem meet : ∀ i j : Fin 6, i ≠ j → ∃ x,
    (x = L i ∨ x = R i) ∧ (x = L j ∨ x = R j) ∧
    ∀ y, incidence i x y → ¬ incidence j x y := by
  unfold incidence
  decide +kernel

theorem six_needed {q : ℕ} (h : Free adj q) : 6 ≤ q := by
  obtain ⟨c,p,s⟩ := h
  let f := fun i => c (L i) (A i)
  have seen (i : Fin 6) (x : Vertex) (hx : x = L i ∨ x = R i) :
      ∃ y, incidence i x y ∧ f i = c x y := by
    rcases hx with rfl|rfl
    · exact ⟨A i,Or.inl ⟨rfl,rfl⟩,rfl⟩
    rcases transfer simple p s (has_patch i) with h|h
    · exact ⟨U i,Or.inr ⟨rfl,Or.inl rfl⟩,h⟩
    · exact ⟨W i,Or.inr ⟨rfl,Or.inr rfl⟩,h⟩
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    obtain ⟨x,xi,xj,hx⟩ := meet i j hn
    obtain ⟨y,hy,ey⟩ := seen i x xi
    obtain ⟨z,hz,ez⟩ := seen j x xj
    have eq := p.inj (adjacent _ _ _ hy) (adjacent _ _ _ hz)
      (ey.symm.trans (he.trans ez))
    exact hx y hy (eq.symm ▸ hz)
  simpa using Fintype.card_le_of_injective f hi

theorem free_iff (q : ℕ) : Free adj q ↔ 6 ≤ q := by
  refine ⟨six_needed, fun h => ?_⟩
  let f : Fin 6 → Fin q := Fin.castLE h
  have hf : Function.Injective f := by
    intro x y e
    have he := congrArg (fun z : Fin q => z.val) e
    exact Fin.ext he
  refine ⟨fun x y => f (paint x y), ⟨?_,?_⟩,?_⟩
  · intro x y e
    exact congrArg f (paint_proper.sym e)
  · intro x y z e d k
    exact paint_proper.inj e d (hf k)
  · intro x y z w e d u v a b
    exact (paint_safe e d u v a b).imp (congrArg f) (congrArg f)

theorem triangle :
    Fintype.card Vertex = 15 ∧ Simple adj ∧ Degree adj 4 ∧ Index adj 4 ∧
    ∀ q, Free adj q ↔ 6 ≤ q :=
  ⟨Fintype.card_fin _,simple,degree,index,free_iff⟩

end Sharp.Pair

namespace Sharp.Pair

noncomputable section
variable {E V : Type} {L R : E → V} {e d : E} {q : ℕ}

abbrev Network (V E : Type) := V ⊕ (E × Fin 4)

private noncomputable def slot (L R : E → V) (e : E) (i : Fin 6) : Network V E :=
  if i = 0 then .inl (L e) else if i = 1 then .inl (R e)
  else .inr (e, ⟨i.val - 2, by omega⟩)

private noncomputable def port (i j : Fin 6) : Prop :=
  10 * min i.val j.val + max i.val j.val ∈ [2,3,14,15,24,25,34,35]

private noncomputable instance portDec (i j) : Decidable (port i j) := by unfold port; infer_instance

private noncomputable def Face (L R : E → V) (e : E) (x y : Network V E) : Prop :=
  ∃ i j, port i j ∧ slot L R e i = x ∧ slot L R e j = y

/-- Substitute the two-terminal patch for every labelled edge e with
endpoints L e and R e. Parallel base edges are allowed. -/
noncomputable def net (L R : E → V) (x y : Network V E) := ∃ e, Face L R e x y

private noncomputable def inner (e : E) (x : Network V E) : Prop := ∃ i, x = .inr (e,i)
private noncomputable def terminal (L R : E → V) (e : E) (x : Network V E) : Prop :=
  x = .inl (L e) ∨ x = .inl (R e)

variable {x y z w : Network V E}

private theorem slot_inj (h : ∀ e, L e ≠ R e) (e : E) : Function.Injective (slot L R e) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [slot,h e,Ne.symm (h e)]

private theorem swap (a : Face L R e x y) : Face L R e y x := by
  obtain ⟨i,j,ij,rfl,rfl⟩ := a
  exact ⟨j,i,(show ∀ i j, port i j → port j i by decide) i j ij,rfl,rfl⟩

theorem net_simple (h : ∀ e, L e ≠ R e) : Simple (net L R) := by
  constructor
  · rintro x ⟨e,i,j,ij,rfl,u⟩
    cases slot_inj h e u
    exact (show ∀ i, ¬port i i by decide) _ ij
  · rintro x y ⟨e,a⟩
    exact ⟨e,swap a⟩

private theorem locate (L R : E → V) (e : E) (i : Fin 6) :
    inner e (slot L R e i) ∨ terminal L R e (slot L R e i) ∧ (i = 0 ∨ i = 1) := by
  unfold slot
  split_ifs with a b
  · exact Or.inr ⟨Or.inl rfl,Or.inl a⟩
  · exact Or.inr ⟨Or.inr rfl,Or.inr b⟩
  exact Or.inl ⟨_,rfl⟩

private theorem owner (a : Face L R e x y) (p : inner d x) : e = d := by
  obtain ⟨i,j,_,rfl,rfl⟩ := a
  obtain ⟨k,u⟩ := p
  rcases locate L R e i with ⟨l,r⟩|⟨v,_⟩
  · exact (Prod.mk.inj (Sum.inr.inj (r.symm.trans u))).1
  · rcases v with v|v <;> rw [v] at u <;> contradiction

private theorem outer_index {i} (o : terminal L R e (slot L R e i)) : i = 0 ∨ i = 1 := by
  rcases locate L R e i with ⟨_,h⟩|⟨_,hi⟩
  · rcases o with o|o <;> rw [o] at h <;> contradiction
  exact hi

private theorem crossing (a : Face L R e x y) (b : Face L R d x z) (ne : e ≠ d) :
    terminal L R e x ∧ inner e y := by
  obtain ⟨i,j,ij,rfl,rfl⟩ := a
  rcases locate L R e i with p|⟨o,oi⟩
  · exact (ne (owner b p).symm).elim
  refine ⟨o,?_⟩
  rcases locate L R e j with p|⟨_,oj⟩
  · exact p
  exact False.elim ((show ∀ i j, port i j → (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) → False by
    decide) i j ij oi oj)

private theorem unique_face (a : Face L R e x y) (b : Face L R d x y) : e = d := by
  by_contra ne
  exact ne (owner (swap b) (crossing a b ne).2).symm

private theorem unique_terminal (h : ∀ e, L e ≠ R e)
    (a : Face L R e x y) (b : Face L R e z y) (p : terminal L R e x)
    (q : terminal L R e z) : x = z := by
  obtain ⟨i,j,ij,rfl,rfl⟩ := a
  obtain ⟨k,t,kt,rfl,eq⟩ := b
  cases slot_inj h e eq
  have uni : ∀ i k j, port i j → port k j → (i = 0 ∨ i = 1) → (k = 0 ∨ k = 1) →
      i = k := by decide
  exact congrArg _ (uni _ _ _ ij kt (outer_index p) (outer_index q))

private theorem corner (h : ∀ e, L e ≠ R e) {m n : E}
    (a : Face L R e x y) (b : Face L R d y z) (c : Face L R m z w)
    (f : Face L R n w x) (ny : y ≠ w) : e = d := by
  by_contra ne
  obtain ⟨p,ix⟩ := crossing (swap a) b ne
  have iz := (crossing b (swap a) (Ne.symm ne)).2
  have hn := owner (swap f) ix
  have hm := owner c iz
  subst n m
  exact ny (unique_terminal h (swap a) f p (crossing f (swap c) ne).1)

/-- The pair at a base edge is ordered only for convenience. Each of its
two labels must be absent on every other base edge with a common endpoint. -/
noncomputable def pairLists (L R : E → V) (q : ℕ) :=
  ∃ f : E → Bool → Fin q, (∀ e, f e false ≠ f e true) ∧
    ∀ (e d : E) (v : V), e ≠ d → (v = L e ∨ v = R e) → (v = L d ∨ v = R d) →
      ∀ i j, f e i ≠ f d j

private theorem read_pairs (h : ∀ e, L e ≠ R e) (ok : Free (net L R) q) :
    pairLists L R q := by
  obtain ⟨c,p,s⟩ := ok
  let t := slot L R
  have edge (e) (i j : Fin 6) (ij : port i j) : net L R (t e i) (t e j) :=
    ⟨e,i,j,ij,rfl,rfl⟩
  let pick (i : Bool) : Fin 6 := if i then 3 else 2
  let f (e) (i) := c (t e 0) (t e (pick i))
  have part (e) (i : Bool) :
      Patch (net L R) (t e 0) (t e 1) (t e (pick i)) (t e (pick (!i))) (t e 4) (t e 5) := by
    cases i <;> unfold pick <;> simp only [Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_false,if_true] <;>
      exact ⟨edge _ _ _ (by decide),edge _ _ _ (by decide),
        edge _ _ _ (by decide),edge _ _ _ (by decide),
        edge _ _ _ (by decide),edge _ _ _ (by decide),
        edge _ _ _ (by decide),edge _ _ _ (by decide),
        (slot_inj h e).ne (by decide),(slot_inj h e).ne (by decide),
        (slot_inj h e).ne (by decide),(slot_inj h e).ne (by decide),
        (slot_inj h e).ne (by decide),(slot_inj h e).ne (by decide)⟩
  have seen (e) (v : V) (hv : v = L e ∨ v = R e) (i : Bool) :
      ∃ y, Face L R e (.inl v) y ∧ f e i = c (.inl v) y := by
    rcases hv with rfl|rfl
    · exact ⟨_,⟨0,pick i,by cases i <;> decide,rfl,rfl⟩,rfl⟩
    rcases transfer (net_simple h) p s (part e i) with a|a
    · exact ⟨_,⟨1,4,by decide,rfl,rfl⟩,a⟩
    · exact ⟨_,⟨1,5,by decide,rfl,rfl⟩,a⟩
  refine ⟨f,?_,?_⟩
  · intro e eq
    exact (slot_inj h e).ne (show (2 : Fin 6) ≠ 3 by decide)
      (p.inj (edge e 0 2 (by decide)) (edge e 0 3 (by decide)) eq)
  · intro e d v ne hv hw i j eq
    obtain ⟨a,u,ua⟩ := seen e v hv i
    obtain ⟨b,k,kb⟩ := seen d v hw j
    have same := p.inj ⟨e,u⟩ ⟨d,k⟩ (ua.symm.trans (eq.trans kb))
    subst b
    exact ne (unique_face u k)

private noncomputable def tone (i j : Fin 6) : Fin 3 :=
  let m := 10 * min i.val j.val + max i.val j.val
  if m ∈ [2,14,35] then 0 else if m ∈ [3,15,24] then 1 else 2

private theorem table :
    (∀ i j, port i j → tone i j = tone j i) ∧
    (∀ i j k, port i j → port i k → tone i j = tone i k → j = k) ∧
    (∀ i j k l, port i j → port j k → port k l → port l i → i ≠ k → j ≠ l →
      tone i j = tone k l ∨ tone j k = tone l i) ∧
    (∀ i j, port i j → (i = 0 ∨ i = 1) → tone i j ≠ 2) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

private theorem extra (hq : 3 ≤ q) (a b : Fin q) : ∃ z : Fin q, z ≠ a ∧ z ≠ b := by
  let i : Fin 3 → Fin q := Fin.castLE hq
  have hi : Function.Injective i := by
    intro s t u
    have he := congrArg (fun z : Fin q => z.val) u
    exact Fin.ext he
  by_contra! hn
  have either (j : Fin 3) : i j = a ∨ i j = b := or_iff_not_imp_left.mpr (hn (i j))
  have c01 := hi.ne (show (0 : Fin 3) ≠ 1 by decide)
  have c02 := hi.ne (show (0 : Fin 3) ≠ 2 by decide)
  have c12 := hi.ne (show (1 : Fin 3) ≠ 2 by decide)
  rcases either 0 with r|r <;> rcases either 1 with s|s <;>
    rcases either 2 with t|t <;>
    first | exact c01 (r.trans s.symm) | exact c02 (r.trans t.symm) | exact c12 (s.trans t.symm)

private theorem fill_pairs (h : ∀ e, L e ≠ R e) (hq : 3 ≤ q)
    (lists : pairLists L R q) : Free (net L R) q := by
  obtain ⟨f,di,dj⟩ := lists
  choose third fresh₀ fresh₁ using fun e => extra hq (f e false) (f e true)
  let decode (e) (i : Fin 3) := if i = 2 then third e else f e (decide (i = 1))
  have inj (e : E) : Function.Injective (decode e) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [decode,di e,Ne.symm (di e),fresh₀ e,fresh₁ e,Ne.symm (fresh₀ e),Ne.symm (fresh₁ e)]
  have possible (x y : Network V E) : ∃ k : Fin q,
      ∀ e i j, port i j → slot L R e i = x → slot L R e j = y → k = decode e (tone i j) := by
    by_cases ok : net L R x y
    · obtain ⟨e,i,j,ij,rfl,rfl⟩ := ok
      refine ⟨decode e (tone i j),?_⟩
      intro d a b ab u v
      have ed := unique_face (e := e) (d := d)
        (show Face L R e (slot L R e i) (slot L R e j) from ⟨i,j,ij,rfl,rfl⟩)
        ⟨a,b,ab,u,v⟩
      subst d
      cases slot_inj h e u
      cases slot_inj h e v
      rfl
    refine ⟨⟨0,by omega⟩,?_⟩
    intro e i j ij u v
    exact (ok ⟨e,i,j,ij,u,v⟩).elim
  choose c hc using possible
  have same_end (e d : E) (x : Network V E) (u : terminal L R e x)
      (v : terminal L R d x) :
      ∃ t, (t = L e ∨ t = R e) ∧ (t = L d ∨ t = R d) := by
    rcases u with rfl|rfl
    · exact ⟨L e, Or.inl rfl, by simpa [terminal] using v⟩
    · exact ⟨R e, Or.inr rfl, by simpa [terminal] using v⟩
  refine ⟨c,⟨?_,?_⟩,?_⟩
  · rintro x y ⟨e,i,j,ij,rfl,rfl⟩
    have ji := (show ∀ i j, port i j → port j i by decide) i j ij
    rw [hc _ _ e i j ij rfl rfl,hc _ _ e j i ji rfl rfl,table.1 i j ij]
  · rintro x y z ⟨e,a⟩ ⟨d,b⟩ eq
    by_cases ed : e = d
    · subst d
      obtain ⟨i,j,ij,rfl,rfl⟩ := a
      obtain ⟨s,t,st,u,rfl⟩ := b
      have si := slot_inj h e u
      subst s
      rw [hc _ _ e i j ij rfl rfl,hc _ _ e i t st rfl rfl] at eq
      exact congrArg _ (table.2.1 i j t ij st (inj e eq))
    have u := (crossing a b ed).1
    have v := (crossing b a (Ne.symm ed)).1
    obtain ⟨o,uo,vo⟩ := same_end e d x u v
    obtain ⟨i,j,ij,si,sj⟩ := a
    obtain ⟨k,l,kl,sk,sl⟩ := b
    rw [hc _ _ e i j ij si sj,hc _ _ d k l kl sk sl] at eq
    rw [← si] at u
    rw [← sk] at v
    have ne₁ := table.2.2.2 _ _ ij (outer_index u)
    have ne₂ := table.2.2.2 _ _ kl (outer_index v)
    simp only [decode,if_neg ne₁,if_neg ne₂] at eq
    exact (dj e d o ed uo vo _ _ eq).elim
  · rintro x y z w ⟨e,a⟩ ⟨d,b⟩ ⟨m,k⟩ ⟨n,l⟩ xz yw
    have ed := corner h a b k l yw
    have dm := corner h b k l a xz.symm
    have mn := corner h k l a b yw.symm
    subst n m d
    obtain ⟨i,j,ij,rfl,rfl⟩ := a
    obtain ⟨u,t,ut,uj,rfl⟩ := b
    obtain ⟨v,r,vr,vt,rfl⟩ := k
    obtain ⟨s,p,sp,sr,pi⟩ := l
    have hj := slot_inj h e uj
    have ht := slot_inj h e vt
    have hr := slot_inj h e sr
    have hi := slot_inj h e pi
    subst u v s p
    rw [hc _ _ e i j ij rfl rfl,hc _ _ e t r vr rfl rfl,
      hc _ _ e j t ut rfl rfl,hc _ _ e r i sp rfl rfl]
    exact (table.2.2.1 i j t r ij ut vr sp (mt (congrArg _) xz) (mt (congrArg _) yw)).imp
      (congrArg (decode e)) (congrArg (decode e))

/-- Every base graph, with at least one edge and without loops, has
an exact two-fold edge-colouring interpretation on the substituted host.
Finiteness and the exclusion of parallel edges are unnecessary. -/
theorem net_iff [Nonempty E] (h : ∀ e, L e ≠ R e) (q : ℕ) :
    Free (net L R) q ↔ 3 ≤ q ∧ pairLists L R q := by
  refine ⟨fun ok => ⟨?_,read_pairs h ok⟩,fun ok => fill_pairs h ok.1 ok.2⟩
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨c,p,_⟩ := ok
  let a (i : Fin 3) : Fin 6 := if i = 0 then 0 else if i = 1 then 4 else 5
  have a_mem : ∀ i, port 2 (a i) := by unfold a; decide
  have ai : ∀ i j, a i = a j → i = j := by unfold a; decide
  have edge (i) : net L R (slot L R e 2) (slot L R e (a i)) := ⟨e,2,a i,a_mem i,rfl,rfl⟩
  have inj : Function.Injective (fun i => c (slot L R e 2) (slot L R e (a i))) :=
    fun i j eq => ai i j (slot_inj h e (p.inj (edge i) (edge j) eq))
  simpa using Fintype.card_le_of_injective _ inj

end

end Sharp.Pair
