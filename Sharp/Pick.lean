import Sharp.Base

namespace Sharp

private noncomputable def offset (i : Fin 5) : Fin 5 :=
  if i = 2 then 4 else if i = 4 then 2 else i

private theorem offset_inj : ∀ i j, offset i = offset j → i = j := by decide

private noncomputable def rotate {q : ℕ} (hq : 5 ≤ q) (t : Fin q) (s : Fin 5) : Fin q :=
  if h : t.val + s.val < q then ⟨t.val + s.val,h⟩
  else ⟨t.val + s.val - q,by omega⟩

private theorem fixed_offset {q : ℕ} (hq : 5 ≤ q) {a b : Fin q} (s : Fin 5)
    (e : rotate hq a s = rotate hq b s) : a = b := by
  rw [Fin.ext_iff] at e
  unfold rotate at e
  split_ifs at e <;> dsimp only at e <;> omega

private theorem fixed_start {q : ℕ} (hq : 5 ≤ q) (a : Fin q) {i j : Fin 5}
    (e : rotate hq a i = rotate hq a j) : i = j := by
  rw [Fin.ext_iff] at e
  unfold rotate at e
  split_ifs at e <;> dsimp only at e <;> omega

private theorem no_return {q : ℕ} (hq : 5 ≤ q) {a b : Fin q}
    (e : rotate hq a 1 = b) : a ≠ rotate hq b 2 := by
  intro d
  rw [Fin.ext_iff] at e d
  unfold rotate at e d
  split_ifs at e d <;> dsimp only at e d <;> omega

/-- Both endpoints can use the same offset. Use +1 unless it hits the other
endpoint. In that event +2 works in both directions. -/
theorem pick {q : ℕ} (hq : 5 ≤ q) :
    ∃ f : Fin q → Fin 5 → Fin q, (∀ t, Function.Injective (f t)) ∧
      (∀ t, f t 0 = t) ∧ ∀ a b : Fin q, a ≠ b →
        ∃ u : Bool, f a (if u then 1 else 4) ≠ b ∧
          a ≠ f b (if u then 1 else 4) ∧
          f a (if u then 1 else 4) ≠ f b (if u then 1 else 4) := by
  let f := fun t i => rotate hq t (offset i)
  have fi (t) : Function.Injective (f t) :=
    fun _ _ e => offset_inj _ _ (fixed_start hq t e)
  refine ⟨f,fi,?_,?_⟩
  · intro t
    change rotate hq t 0 = t
    unfold rotate
    rw [Fin.ext_iff]
    split_ifs <;> dsimp only <;> omega
  intro a b ab
  have ne (i) : f a i ≠ f b i := fun e => ab (fixed_offset hq (offset i) e)
  by_cases e : f a 1 = b
  · refine ⟨false,?_,?_,ne 4⟩
    · exact fun d => (show (4 : Fin 5) ≠ 1 by decide) (fi a (d.trans e.symm))
    · exact no_return hq e
  by_cases d : f b 1 = a
  · refine ⟨false,?_,?_,ne 4⟩
    · exact Ne.symm (no_return hq d)
    · exact fun m => (show (1 : Fin 5) ≠ 4 by decide) (fi b (d.trans m))
  exact ⟨true,e,Ne.symm d,ne 1⟩

end Sharp
