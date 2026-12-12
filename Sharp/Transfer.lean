import Sharp.Signal

namespace Sharp
open Finset

structure Input (R : Sites) (n : ℕ) : Prop where
  sym : ∀ {i j}, R i j → R j i
  ends : ∀ {i j}, R i j → i < n ∧ i ≠ j

def VProper {C : Type} (R : Sites) (t : ℕ → C) := ∀ i j, R i j → t i ≠ t j

noncomputable def turn (R : Sites) (s : Slot) : Slot := by
  classical
  exact if R s.1 s.2 then (s.2,s.1) else s

def box (n : ℕ) : Sites := fun i k => i < n ∧ k < 4*n

noncomputable def board (R : Sites) (n : ℕ) := G (box n) (pin (turn R))

variable {R : Sites} {n q : ℕ}

theorem invol (h : Input R n) : Function.Involutive (turn R) := by
  rintro ⟨i,j⟩
  by_cases a : R i j
  · simp [turn,a,h.sym a]
  · simp [turn,a]

theorem extract {C : Type} {c : Node → Node → C} (h : Input R n)
    (p : Proper (board R n) c) (s : Safe (board R n) c) :
    VProper R (readOut (pin (turn R)) c) := by
  intro i j e
  obtain ⟨hi,ne⟩ := h.ends e
  have hj := (h.ends (h.sym e)).1
  exact conflict (invol h) p s i j j i (by simp [turn,e]) (by simp [ne])
    (fun _ hl => ⟨hi,by omega⟩) (fun _ hl => ⟨hj,by omega⟩)

/-- Surjectivity on every prescribed proper vertex colouring, including
vertices of degree zero, with no additional labels beyond the floor. -/
theorem extension (h : Input R n) (hq : 5 ≤ q) (t : ℕ → Fin q) (pt : VProper R t) :
    ∃ c : Node → Node → Fin q, Proper (board R n) c ∧ Safe (board R n) c ∧
      (∀ i < n, readOut (pin (turn R)) c i = t i) ∧
      ∃ F B, Matches (box n) (pin (turn R)) F B (fun _ _ => false) c := by
  have hh : ∀ s, turn R s ≠ s → t s.1 ≠ t (turn R s).1 := by
    rintro ⟨i,j⟩
    by_cases e : R i j
    · intro _
      simpa [turn,e] using pt i j e
    · simp [turn,e]
  obtain ⟨c,p,s,r,hmat⟩ := prescribe hq (invol h) (A:=box n) (fun s => t s.1)
    (fun _ _ _ _ => rfl) hh
  exact ⟨c,p,s,(fun i hi => r i 0 ⟨hi,by omega⟩),hmat⟩

theorem transfer (h : Input R n) (hn : 0 < n) :
    Simple (board R n) ∧ Degree (board R n) 5 ∧ Index (board R n) 5 ∧
    (∀ q, Free (board R n) q ↔ 5 ≤ q ∧ ∃ t : ℕ → Fin q, VProper R t) ∧
    ∃ S : Finset Node, S.card ≤ 40*n*n ∧ ∀ x y, board R n x y → x ∈ S ∧ y ∈ S := by
  obtain ⟨d,a⟩ := parameters (invol h) (show box n 0 0 from ⟨hn,by omega⟩)
  obtain ⟨u,b⟩ := finite_graph (A:=box n) (n:=n) (m:=4*n) (fun _ _ h => h) (pin (turn R))
  refine ⟨graph ..,d,a,?_,_,?_,b⟩
  · intro q
    constructor
    · rintro ⟨c,p,s⟩
      exact ⟨a.2 c p,_,extract h p s⟩
    · rintro ⟨hq,t,pt⟩
      obtain ⟨c,p,s,_⟩ := extension h hq t pt
      exact ⟨c,p,s⟩
  · exact u.trans (by simp only [show (40:ℕ) = 4*10 by rfl]; exact le_of_eq (by ac_rfl))

def complete (n : ℕ) : Sites := fun i j => i<n ∧ j<n ∧ i≠j

theorem full_input (n) : Input (complete n) n :=
  ⟨fun h => ⟨h.2.1,h.1,h.2.2.symm⟩,fun h => ⟨h.1,h.2.2⟩⟩

noncomputable def W (n : ℕ) := board (complete n) n

theorem fixed (hn : 5 ≤ n) :
    Simple (W n) ∧ Degree (W n) 5 ∧ Index (W n) 5 ∧
    (∀ q, Free (W n) q ↔ n ≤ q) ∧
    ∃ S : Finset Node, S.card ≤ 40*n*n ∧ ∀ x y, W n x y → x ∈ S ∧ y ∈ S := by
  obtain ⟨s,d,a,b,u⟩ := transfer (full_input n) (by omega)
  refine ⟨s,d,a,?_,u⟩
  intro q
  rw [W,b]
  constructor
  · rintro ⟨_,t,ht⟩
    have hi : Function.Injective (fun i : Fin n => t i.val) :=
      fun i j h => Fin.ext (Classical.byContradiction fun he =>
        ht _ _ ⟨i.isLt,j.isLt,he⟩ h)
    simpa using Fintype.card_le_of_injective _ hi
  · intro hq
    refine ⟨by omega,fun i => if hi : i < q then ⟨i,hi⟩ else ⟨0,by omega⟩,?_⟩
    rintro i j ⟨hi,hj,ne⟩
    simp [show i < q by omega,show j < q by omega,ne]

end Sharp
