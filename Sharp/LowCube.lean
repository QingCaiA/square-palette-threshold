import Sharp.LowTripod

namespace Low
variable {V : Type} {g : V → V → Prop} {u x y z a b c : V}

/-- Three squares through u, one for each pair of incident edges.
Coincidences between opposite corners are allowed. -/
structure Corner (g : V → V → Prop) (u x y z a b c : V) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  ua : u ≠ a
  ub : u ≠ b
  uc : u ≠ c
  ux : g u x
  uy : g u y
  uz : g u z
  ay : g a y
  az : g a z
  bx : g b x
  bz : g b z
  cx : g c x
  cy : g c y

open Classical in
private noncomputable def tag (x y z t : V) : Fin 4 :=
  if t = x then 1 else if t = y then 2 else if t = z then 3 else 0

private theorem tag_inj {r s : V} (e : tag x y z r = tag x y z s)
    (same : ¬tri x y z r → ¬tri x y z s → r = s) : r = s := by
  unfold tag at e
  split_ifs at e <;> first | contradiction | (subst_vars; rfl) | (apply same <;> simp_all [tri])

/-- A one-factorization of the tetrahedron. -/
private noncomputable def shade (i j : Fin 4) : Fin 3 :=
  if i.val+j.val = 3 then 2 else if i.val+j.val = 2 ∨ i.val+j.val = 4 then 1 else 0

private theorem mirror : ∀ i j, shade i j = shade j i := by decide

private theorem loyal : ∀ i j k, i ≠ j → i ≠ k → shade i j = shade i k → j = k := by decide

private theorem tetra (h : Subcubic g) (ih : Smaller g) (k : Corner g u x y z a b c)
    (xy : g x y) (xz : g x z) (yz : g y z) : Colors g := by
  let S := fun t => t = u ∨ tri x y z t
  have ux := h.sep k.ux
  have uy := h.sep k.uy
  have uz := h.sep k.uz
  have cl {t w} (s : S t) (e : g t w) : S w := by
    rcases s with rfl | rfl | rfl | rfl
    · exact .inr (h.full k.ux k.uy k.uz k.xy k.xz k.yz e)
    · rcases h.full (h.rev k.ux) xy xz uy uz k.yz e with i|i|i
      · exact .inl i
      · exact .inr (.inr (.inl i))
      · exact .inr (.inr (.inr i))
    · rcases h.full (h.rev k.uy) (h.rev xy) yz ux uz k.xz e with i|i|i
      · exact .inl i
      · exact .inr (.inl i)
      · exact .inr (.inr (.inr i))
    · rcases h.full (h.rev k.uz) (h.rev xz) (h.rev yz) ux uy k.xy e with i|i|i
      · exact .inl i
      · exact .inr (.inl i)
      · exact .inr (.inr (.inl i))
  let p := tag x y z
  have inj {t w} (st : S t) (sw : S w) (e : p t = p w) : t = w :=
    tag_inj e (fun a' b' => (st.resolve_right a').trans (sw.resolve_right b').symm)
  have sep {t w} (st : S t) (i : g t w) : p t ≠ p w := fun he => h.sep i (inj st (cl st i) he)
  refine block h ih S (fun t w => shade (p t) (p w)) (.inl rfl) k.ux cl
    (fun _ _ => mirror _ _) ?_
  intro t r s st i j eq
  exact inj (cl st i) (cl st j) (loyal _ _ _ (sep st i) (sep st j) eq)

private theorem cube (h : Subcubic g) (ih : Smaller g) (co : Covered g)
    (k : Corner g u x y z a b c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ax : a ≠ x) (by' : b ≠ y) (cz : c ≠ z) : Colors g := by
  let P := tri x y z
  let B := fun t => t = u ∨ tri a b c t
  have starX {w} := fun (i : g x w) => h.full (h.rev k.ux) (h.rev k.bx) (h.rev k.cx) k.ub k.uc bc i
  have starY {w} := fun (i : g y w) => h.full (h.rev k.uy) (h.rev k.ay) (h.rev k.cy) k.ua k.uc ac i
  have starZ {w} := fun (i : g z w) => h.full (h.rev k.uz) (h.rev k.az) (h.rev k.bz) k.ua k.ub ab i
  have frame : Belt g P B := by
    constructor
    · intro t pt
      rcases pt with rfl|rfl|rfl
      · simp [B,tri,(h.sep k.ux).symm,ax.symm,(h.sep k.bx).symm,(h.sep k.cx).symm]
      · simp [B,tri,(h.sep k.uy).symm,(h.sep k.ay).symm,by'.symm,(h.sep k.cy).symm]
      · simp [B,tri,(h.sep k.uz).symm,(h.sep k.az).symm,(h.sep k.bz).symm,cz.symm]
    · intro t w pt i
      unfold B tri
      rcases pt with rfl|rfl|rfl
      · have := starX i
        tauto
      · have := starY i
        tauto
      · have := starZ i
        tauto
    · intro t bt
      rcases bt with rfl|rfl|rfl|rfl
      · exact ⟨x,y,.inl rfl,.inr (.inl rfl),k.xy,k.ux,k.uy⟩
      · exact ⟨y,z,.inr (.inl rfl),.inr (.inr rfl),k.yz,k.ay,k.az⟩
      · exact ⟨x,z,.inl rfl,.inr (.inr rfl),k.xz,k.bx,k.bz⟩
      · exact ⟨x,y,.inl rfl,.inr (.inl rfl),k.xy,k.cx,k.cy⟩
  let p := tag x y z
  let q := tag a b c
  have sep {t w} (bw : B w) (i : g t w) : p t ≠ q w := by
    by_cases pt : P t
    · rcases pt with rfl|rfl|rfl
      · rcases starX i with rfl|rfl|rfl <;>
          simp [p,q,tag,k.ua,k.ub,k.uc,ab.symm,ac.symm,bc.symm]
      · rcases starY i with rfl|rfl|rfl <;>
          simp [p,q,tag,k.xy.symm,k.ua,k.ub,k.uc,ac.symm,bc.symm]
      · rcases starZ i with rfl|rfl|rfl <;>
          simp [p,q,tag,k.xz.symm,k.yz.symm,k.ua,k.ub,k.uc,ab.symm]
    · have ne : w ≠ u := by
        rintro rfl
        exact pt (h.full k.ux k.uy k.uz k.xy k.xz k.yz (h.rev i))
      have zero : p t = 0 := by
        unfold P tri at pt
        simp only [not_or] at pt
        simp [p,tag,pt]
      rw [zero]
      rcases bw.resolve_left ne with rfl|rfl|rfl <;> simp [q,tag,ab.symm,ac.symm,bc.symm]
  refine frame.color h ih co (.inl rfl) (h.rev k.ux) (fun t w => shade (p t) (q w)) ?_ ?_
  · intro t r s _ br bs i j eq
    exact tag_inj (loyal _ _ _ (sep br i) (sep bs j) eq)
      (fun m n => (br.resolve_right m).trans (bs.resolve_right n).symm)
  · intro t r s bt i j eq
    have eq' : shade (q t) (p r) = shade (q t) (p s) :=
      (mirror _ _).trans (eq.trans (mirror _ _))
    apply tag_inj (loyal _ _ _ (sep bt (h.rev i)).symm (sep bt (h.rev j)).symm eq')
    intro nr ns
    exact Classical.byContradiction fun ne => nr (frame.other h bt (h.rev j) ns i ne)

theorem corner_color (h : Subcubic g) (ih : Smaller g) (co : Covered g)
    (k : Corner g u x y z a b c) : Colors g := by
  have bundle (t) (ut : u ≠ t) (tx : g t x) (ty : g t y) (tz : g t z) : Colors g :=
    bundle_color h ih co (u:=u) (v:=t) (x:=x) (y:=y) (z:=z)
      ⟨ut,k.xy,k.xz,k.yz,k.ux,k.uy,k.uz,tx,ty,tz⟩
  by_cases ab : a = b
  · subst b
    exact bundle a k.ua k.bx k.ay k.az
  by_cases ac : a = c
  · subst c
    exact bundle a k.ua k.cx k.ay k.az
  by_cases bc : b = c
  · subst c
    exact bundle b k.ub k.bx k.cy k.bz
  have xz (xy : g x y) : g x z := by
    have i := h.full (h.rev k.uy) (h.rev k.ay) (h.rev k.cy) k.ua k.uc ac (h.rev xy)
    have xa := (i.resolve_left (h.sep k.ux).symm).resolve_right (h.sep k.cx).symm
    exact xa.symm ▸ k.az
  have yz (xy : g x y) : g y z := by
    have i := h.full (h.rev k.ux) (h.rev k.bx) (h.rev k.cx) k.ub k.uc bc xy
    have yb := (i.resolve_left (h.sep k.uy).symm).resolve_right (h.sep k.cy).symm
    exact yb.symm ▸ k.bz
  have complete (xy : g x y) := tetra h ih k xy (xz xy) (yz xy)
  by_cases ax : a = x
  · exact complete (ax ▸ k.ay)
  by_cases by' : b = y
  · exact complete (h.rev (by' ▸ k.bx))
  by_cases cz : c = z
  · have zx : g z x := cz ▸ k.cx
    have i := h.full (h.rev k.uz) (h.rev k.az) (h.rev k.bz) k.ua k.ub ab zx
    exact (ax ((i.resolve_left (h.sep k.ux).symm).resolve_right (h.sep k.bx).symm).symm).elim
  exact cube h ih co k ab ac bc ax by' cz

end Low
