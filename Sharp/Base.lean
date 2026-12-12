import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

namespace Sharp

variable {V C : Type}

structure Proper (g : V → V → Prop) (c : V → V → C) : Prop where
  sym : ∀ {x y}, g x y → c x y = c y x
  inj : ∀ {x y z}, g x y → g x z → c x y = c x z → y = z

def Safe (g : V → V → Prop) (c : V → V → C) : Prop :=
  ∀ ⦃x y z w⦄, g x y → g y z → g z w → g w x → x ≠ z → y ≠ w →
    c x y = c z w ∨ c y z = c w x

def Simple (g : V → V → Prop) := (∀ x, ¬ g x x) ∧ ∀ x y, g x y → g y x

def Free (g : V → V → Prop) (q : ℕ) :=
  ∃ c : V → V → Fin q, Proper g c ∧ Safe g c

def AtMost (g : V → V → Prop) (d : ℕ) :=
  ∀ x (S : Finset V), (∀ y ∈ S, g x y) → S.card ≤ d

def Degree (g : V → V → Prop) (d : ℕ) :=
  AtMost g d ∧ ∃ x, ∃ S : Finset V, (∀ y ∈ S, g x y) ∧ S.card = d

def Index (g : V → V → Prop) (d : ℕ) :=
  (∃ c : V → V → Fin d, Proper g c) ∧
  ∀ {q : ℕ} (c : V → V → Fin q), Proper g c → d ≤ q

def Forces (g : V → V → Prop) := ∀ (C : Type) (c : V → V → C), Proper g c → ¬ Safe g c

noncomputable def Edge (i j : Fin 10) : Prop :=
  10 * (min i.val j.val) + (max i.val j.val) ∈
    [1, 3, 2, 12, 13, 14, 15, 23, 24, 26, 45, 47, 56, 67, 8, 38, 9, 89]

noncomputable instance edgeDec (i j : Fin 10) : Decidable (Edge i j) := by unfold Edge; infer_instance

theorem rev {i j} : Edge i j → Edge j i := by
  unfold Edge
  rw [min_comm, max_comm]
  exact id

theorem ir (i) : ¬ Edge i i := by fin_cases i <;> decide

end Sharp
