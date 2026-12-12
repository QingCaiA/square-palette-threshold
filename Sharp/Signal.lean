import Sharp.Force
import Sharp.Plug

namespace Sharp
open Finset

variable {V C : Type} {g : V → V → Prop} {q : ℕ}

theorem star_bound {c : V → V → Fin q} (hc : Proper g c) : AtMost g q := by
  intro x S h
  have hi : Set.InjOn (c x) S := fun y hy z hz => hc.inj (h _ hy) (h _ hz)
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans (by simp)

theorem parameters {A : Sites} {M : Slot → Slot} (hm : Function.Involutive M)
    {i k} (act : A i k) : Degree (G A (pin M)) 5 ∧ Index (G A (pin M)) 5 := by
  obtain ⟨c,hc⟩ := ordinary A hm
  let X := ({1,2,3,8,9} : Finset (Fin 10))
  let f := loc (pin M) i k
  have hs : (X.image f).card = 5 :=
    (card_image_of_injective _ (loc_inj ..)).trans (show X.card=5 by decide)
  have adj (v) (hv : v ∈ X.image f) : G A (pin M) (f 0) v := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact cell act ((show ∀ a ∈ X, Edge 0 a by decide) a ha)
  exact ⟨⟨star_bound hc,f 0,_,adj,hs⟩,⟨c,hc⟩,fun _ h => hs ▸ star_bound h _ _ adj⟩

noncomputable def readOut (P : Ports) (c : Node → Node → C) (i : ℕ) :=
  c (loc P i 0 4) (loc P i 0 5)

theorem signal {A : Sites} {P : Ports} {c : Node → Node → C}
    (p : Proper (G A P) c) (s : Safe (G A P) c)
    (i k : ℕ) (t : ∀ l ≤ k, A i l) :
    c (loc P i k 9) (loc P i k 8) = readOut P c i := by
  have same (l) (h : A i l) := force p s (loc P i l) (loc_inj ..)
    (fun _ _ e => cell h e)
  rw [p.sym (cell (t k le_rfl) (show Edge 9 8 by decide)),(same _ (t k le_rfl)).2]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← (same _ (t _ le_rfl)).1,p.sym (cell (t _ le_rfl) (show Edge 6 7 by decide))]
    exact ih (fun l hl => t l (by omega))

theorem conflict {A : Sites} {M : Slot → Slot} (hm : Function.Involutive M)
    {c : Node → Node → C} (p : Proper (G A (pin M)) c) (s : Safe (G A (pin M)) c)
    (i j v w : ℕ) (he : M (i,j) = (v,w)) (hne : (i,j) ≠ (v,w))
    (hi : ∀ l ≤ 4*j+2, A i l) (hv : ∀ l ≤ 4*w+2, A v l) :
    readOut (pin M) c i ≠ readOut (pin M) c v := by
  intro eq
  have hp : loc (pin M) i (4*j+2) 9 = loc (pin M) v (4*w+2) 9 := by
    have h := pin_eq hm i j
    rw [he] at h
    exact congrArg (fun z => (9,z)) h
  have e := cell (P := pin M) (hi _ le_rfl) (show Edge 9 8 by decide)
  have h := (signal p s i _ hi).trans (eq.trans (signal p s v _ hv).symm)
  rw [hp] at e h
  have u := p.inj e (cell (hv _ le_rfl) (by decide)) h
  simp [loc] at u
  exact hne (Prod.ext u.1 (by dsimp; omega))

end Sharp
