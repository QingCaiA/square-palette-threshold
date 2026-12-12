import Sharp.Glue
import Sharp.Pick
import Mathlib.Data.Nat.Pairing

namespace Sharp
abbrev Slot := ℕ × ℕ

noncomputable def idx (s : Slot) := Nat.pair s.1 s.2

noncomputable def pin (M : Slot → Slot) (i k : ℕ) : ℕ × ℕ :=
  let s := (i,k/4)
  (if k % 4 = 2 then min (idx s) (idx (M s)) else idx s,k%4)

theorem pin_eq {M : Slot → Slot} (hm : Function.Involutive M) (i j : ℕ) :
    pin M i (4*j+2) = pin M (M (i,j)).1 (4*(M (i,j)).2+2) := by
  have h (a b : ℕ) : pin M a (4*b+2) = (min (idx (a,b)) (idx (M (a,b))),2) := by
    simp [pin,show (4*b+2)%4=2 by omega,show (4*b+2)/4=b by omega]
  rw [h,h,Prod.mk.eta,hm _,min_comm]

private theorem other {M : Slot → Slot} (hm : Function.Involutive M)
    {i k j l : ℕ} (h : pin M i k = pin M j l) (ne : i ≠ j ∨ k ≠ l) :
    k%4=2 ∧ l%4=2 ∧ M (i,k/4) = (j,l/4) ∧ idx (i,k/4) ≠ idx (j,l/4) := by
  have hi : Function.Injective idx := Nat.pairEquiv.injective
  have ni : idx (i,k/4) ≠ idx (j,l/4) := by
    intro e
    obtain ⟨he,hh⟩ := Prod.mk.inj (hi e)
    have hl : k%4=l%4 := congrArg Prod.snd h
    omega
  simp only [pin,Prod.mk.injEq] at h
  split_ifs at h <;> try omega
  refine ⟨by omega,by omega,?_,ni⟩
  by_cases ht : idx (M (i,k/4)) = idx (M (j,l/4))
  · exact (ni (congrArg idx (hm.injective (hi ht)))).elim
  have hor : idx (M (i,k/4)) = idx (j,l/4) ∨ idx (i,k/4) = idx (M (j,l/4)) := by omega
  rcases hor with e|e
  · exact hi e
  · exact (congrArg M (hi e)).trans (hm _)

private theorem tips (a : Fin 10) (e : Edge 9 a) : a=0 ∨ a=8 := by
  fin_cases a <;> revert e <;> decide

theorem ordinary (A : Sites) {M : Slot → Slot} (hm : Function.Involutive M) :
    ∃ c : Node → Node → Fin 5, Proper (G A (pin M)) c := by
  let b := fun i k => decide (idx (i,k/4) < idx (M (i,k/4)))
  have s : Scheme A (pin M) (fun _ _ => id) b b := by
    refine ⟨fun _ _ => Function.injective_id,?_,?_⟩
    · intro i k _ _
      exact ⟨rfl,fun h => by simp only [b,show (k+1)/4=k/4 by omega]⟩
    intro i k j l _ _ e ne x y hx hy
    obtain ⟨hk,hl,em,ni⟩ := other hm e ne
    have hb : b i k ≠ b j l := by
      have em' := (congrArg M em.symm).trans (hm _)
      unfold b
      rw [em,em']
      rcases lt_or_gt_of_ne ni with h|h <;> simp [h,not_lt.mpr h.le]
    obtain ⟨h1,h2⟩ := table_tip k (b i k) (b i k) hk
    obtain ⟨h3,h4⟩ := table_tip l (b j l) (b j l) hl
    rcases tips x hx with rfl|rfl <;> rcases tips y hy with rfl|rfl <;>
      simp only [ink,id_eq,h1,h2,h3,h4] <;> cases e1 : b i k <;> cases e2 : b j l <;>
      first | decide | exact (hb (e1.trans e2.symm)).elim
  obtain ⟨c,p,_⟩ := glue s
  exact ⟨c,p⟩

def OptionOK {q : ℕ} (f : Fin q → Fin 5 → Fin q) (a b : Fin q) (u : Bool) :=
  f a (if u then 1 else 4) ≠ b ∧ a ≠ f b (if u then 1 else 4) ∧
  f a (if u then 1 else 4) ≠ f b (if u then 1 else 4)

private theorem flipOK {q : ℕ} (f : Fin q → Fin 5 → Fin q) (a b : Fin q) (u) :
    OptionOK f a b u ↔ OptionOK f b a u :=
  ⟨fun h => ⟨h.2.1.symm,h.1.symm,h.2.2.symm⟩,fun h => ⟨h.2.1.symm,h.1.symm,h.2.2.symm⟩⟩

/-- Only the identified slots have to carry different signals. Consecutive
active blocks on the same chain carry equal signals. -/
theorem prescribe {q : ℕ} (hq : 5 ≤ q) {M : Slot → Slot} (hm : Function.Involutive M)
    {A : Sites} (t : Slot → Fin q)
    (same : ∀ i k, A i k → A i (k+1) → t (i,k/4) = t (i,(k+1)/4))
    (diff : ∀ s, M s ≠ s → t s ≠ t (M s)) :
    ∃ c : Node → Node → Fin q, Proper (G A (pin M)) c ∧ Safe (G A (pin M)) c ∧
    (∀ i k, A i k → c (loc (pin M) i k 4) (loc (pin M) i k 5) = t (i,k/4)) ∧
    ∃ F B, Matches A (pin M) F B (fun _ _ => false) c := by
  classical
  obtain ⟨f,fi,f0,good⟩ := pick hq
  let B (s : Slot) : Bool := if OptionOK f (t s) (t (M s)) true then true else false
  have ok (s) (ne : M s ≠ s) : OptionOK f (t s) (t (M s)) (B s) := by
    obtain ⟨u,hu⟩ := good _ _ (diff s ne)
    unfold B
    split
    · assumption
    · cases u
      · exact hu
      · contradiction
  let F := fun i k => f (t (i,k/4))
  let b := fun i k => B (i,k/4)
  have sc : Scheme A (pin M) F b (fun _ _ => false) := by
    refine ⟨fun _ _ => fi _,?_,?_⟩
    · intro i k t1 t2
      exact ⟨congrArg f (same _ _ t1 t2),fun h => by simp only [b,show (k+1)/4=k/4 by omega]⟩
    intro i k j l _ _ e ne x y hx hy
    obtain ⟨hk,hl,em,ni⟩ := other hm e ne
    have ns : M (i,k/4) ≠ (i,k/4) := by rw [em]; exact mt (congrArg idx) ni.symm
    have bo : b j l = b i k := by
      change B (j,l/4) = B (i,k/4)
      rw [← em]
      unfold B
      rw [hm _,flipOK f (t (M _))]
    have o := ok (i,k/4) ns
    have dd := diff _ ns
    rw [em] at o dd
    change OptionOK _ _ _ (b i k) at o
    obtain ⟨h1,h2⟩ := table_tip k (b i k) false hk
    obtain ⟨h3,h4⟩ := table_tip l (b j l) false hl
    rw [bo] at h3 h4
    rcases tips x hx with rfl|rfl <;> rcases tips y hy with rfl|rfl <;>
      simp only [ink,F,h1,h2,h3,h4,Bool.false_eq_true,if_false,f0,bo]
    · exact o.2.2
    · exact o.1
    · exact o.2.1
    · exact dd
  obtain ⟨c,hc,h⟩ := glue sc
  refine ⟨c,hc,avoid h,?_,F,b,h⟩
  intro i k a
  rw [h a (show Edge 4 5 by decide)]
  unfold ink F
  rw [(table_seam ..).1,f0]

end Sharp
