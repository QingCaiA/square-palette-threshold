import Sharp.Base

namespace Sharp
namespace Old

/-- The nine-vertex example in the last paragraph of section 5 of
Gilboa and Hefetz, arXiv:1507.07381. The hub is vertex 8. -/
noncomputable def adj (x y : Fin 9) :=
  10 * min x.val y.val + max x.val y.val ∈
    [1,12,23,34,45,56,67,7,8,28,48,68,4,26]

noncomputable instance dec (x y) : Decidable (adj x y) := by unfold adj; infer_instance

private noncomputable def colour (x y : Fin 9) : Fin 5 :=
  let a := 10 * min x.val y.val + max x.val y.val
  if a ∈ [1,28,45] then 1 else
  if a ∈ [23,56,7,48] then 2 else
  if a ∈ [4,68] then 3 else
  if a = 26 then 4 else 0

/-- Explicit upper bound for comparison only. -/
theorem five : Free adj 5 := by
  have h : ∀ x y, adj x y → colour x y = colour y x := by decide +kernel
  have j : ∀ x y z, adj x y → adj x z → colour x y = colour x z → y=z := by decide +kernel
  have s : ∀ x y, adj x y → ∀ z, adj y z → ∀ w, adj z w → adj w x →
      x ≠ z → y ≠ w → colour x y = colour z w ∨ colour y z = colour w x := by decide +kernel
  exact ⟨colour,⟨fun e => h _ _ e,fun e d => j _ _ _ e d⟩,
    fun _ _ _ _ e f g l => s _ _ e _ f _ g l⟩

end Old
end Sharp
