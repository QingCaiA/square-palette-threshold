import Sharp.Base
import Sharp.LowMain

namespace Sharp
variable {V : Type}

/-- A finite support is enough, even on an infinite ambient vertex type. -/
theorem low_degree (g : V → V → Prop) (h : Simple g)
    (S : Finset V) (supp : ∀ x y, g x y → x ∈ S ∧ y ∈ S)
    (de : AtMost g 3) : Free g 5 := by
  classical
  let r := fun x y : ↥S => g x.val y.val
  have d (x : ↥S) (T : Finset ↥S) (all : ∀ y ∈ T, r x y) : T.card ≤ 3 := by
    rw [← Finset.card_image_of_injective T (show Function.Injective (fun a : ↥S => a.val) from
      Subtype.val_injective)]
    apply de x.val
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact all z hz
  obtain ⟨c,sy,pr,sq⟩ := Low.subcubic r (fun _ => h.1 _) (fun _ _ => h.2 _ _) d
  let f := fun x y => if hx : x ∈ S then
    (if hy : y ∈ S then c ⟨x,hx⟩ ⟨y,hy⟩ else 0) else 0
  have step {x y} (hx : x ∈ S) (hy : y ∈ S) : f x y = c ⟨x,hx⟩ ⟨y,hy⟩ := by
    simp only [f,dif_pos hx,dif_pos hy]
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro x y i
    obtain ⟨hx,hy⟩ := supp _ _ i
    rw [step hx hy,step hy hx]
    exact sy _ _ i
  · intro x y z i j e
    obtain ⟨hx,hy⟩ := supp _ _ i
    have hz := (supp _ _ j).2
    rw [step hx hy,step hx hz] at e
    exact congrArg Subtype.val (pr _ _ _ i j e)
  · intro x y z w a b d e ne nf
    obtain ⟨hx,hy⟩ := supp _ _ a
    obtain ⟨hz,hw⟩ := supp _ _ d
    rw [step hx hy,step hy hz,step hz hw,step hw hx]
    exact sq _ _ _ _ a b d e (fun m => ne (congrArg Subtype.val m))
      (fun m => nf (congrArg Subtype.val m))

end Sharp
