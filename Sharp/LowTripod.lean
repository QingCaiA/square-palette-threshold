import Sharp.LowBelt

namespace Low
variable {V : Type} {g : V → V → Prop} {x y z u v : V}

/-- A tight two-row configuration. -/
structure Bundle (g : V → V → Prop) (u v x y z : V) : Prop where
  uv : u ≠ v
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  ux : g u x
  uy : g u y
  uz : g u z
  vx : g v x
  vy : g v y
  vz : g v z

noncomputable def tri (x y z t : V) := t = x ∨ t = y ∨ t = z

open Classical in

noncomputable def pos (x y t : V) : Fin 3 :=
  if t = x then 0 else if t = y then 1 else 2

theorem pos_inj {r s : V} (e : pos x y r = pos x y s)
    (same : r ≠ x → r ≠ y → s ≠ x → s ≠ y → r = s) : r = s := by
  unfold pos at e
  split_ifs at e <;> first | contradiction | (apply same <;> assumption) | (subst_vars; rfl)

private noncomputable def latin (a b : Fin 3) : Fin 3 := ⟨(a.val+b.val)%3,by omega⟩

private theorem col : ∀ a b c, latin a b = latin a c → b = c := by decide

private theorem row : ∀ a b c, latin b a = latin c a → b = c := by decide

theorem bundle_color (h : Subcubic g) (ih : Smaller g) (co : Covered g)
    (k : Bundle g u v x y z) : Colors g := by
  let P := fun t => t = u ∨ t = v
  let B := tri x y z
  have arms (t) (a : B t) : g t u ∧ g t v := by
    rcases a with rfl|rfl|rfl
    · exact ⟨h.rev k.ux,h.rev k.vx⟩
    · exact ⟨h.rev k.uy,h.rev k.vy⟩
    · exact ⟨h.rev k.uz,h.rev k.vz⟩
  have b : Belt g P B := by
    constructor
    · intro t pt bt
      rcases pt with rfl | rfl
      · exact h.irr _ (arms _ bt).1
      · exact h.irr _ (arms _ bt).2
    · intro t w pt i
      rcases pt with rfl | rfl
      · exact h.full k.ux k.uy k.uz k.xy k.xz k.yz i
      · exact h.full k.vx k.vy k.vz k.xy k.xz k.yz i
    · intro t bt
      exact ⟨u,v,.inl rfl,.inr rfl,k.uv,arms t bt⟩
  refine b.color h ih co (.inl rfl) k.ux (fun a t => latin (pos u v a) (pos x y t)) ?_ ?_
  · intro t a d _ ba bd _ _ e
    apply pos_inj (col _ _ _ e)
    intro ax ay dx dy
    exact (((ba.resolve_left ax).resolve_left ay).trans
      ((bd.resolve_left dx).resolve_left dy).symm)
  · intro t a d bt i j e
    apply pos_inj (row _ _ _ e)
    intro au av du dv
    exact h.extra (arms t bt).1 (arms t bt).2 k.uv j i du dv au av

end Low
