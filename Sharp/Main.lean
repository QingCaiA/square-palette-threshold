import Sharp.Transfer
import Sharp.Loop
import Sharp.Trim

namespace Sharp

theorem no_test (k : ℕ) :
    let g := W (6+k)
    Simple g ∧ Degree g 5 ∧ Index g 5 ∧
    (∀ q ≤ 5+k, ∀ c : Node → Node → Fin q, Proper g c → ¬ Safe g c) ∧
    Free g (6+k) := by
  obtain ⟨a,b,d,t,_⟩ := fixed (n:=6+k) (by omega)
  exact ⟨a,b,d,fun q h c p s => (show ¬ 6+k ≤ q by omega) ((t q).mp ⟨c,p,s⟩),
    (t _).mpr le_rfl⟩

theorem minimal_squares (N : ℕ) :
    ∃ (g : Node → Node → Prop) (S : Finset Node),
      Minimal S g ∧ N < S.card ∧ AtMost g 5 := by
  obtain ⟨s,f,d,b,h⟩ := closed (m:=N+1) (by omega)
  exact large_base s f d b (by decide) h (long N)

namespace Lift
variable {T : Type} {t : List (T × T)} {k : ℕ}

/-- One lifted board for all attachment orders of the same size. -/
theorem universal {R : Sites} {n : ℕ} (h : Input R n) (hn : 0 < n) (k : ℕ) :
    ∃ g : Branch Node k → Branch Node k → Prop, Simple g ∧
      (∃ S : Finset (Branch Node k), ∀ x y, g x y → x ∈ S ∧ y ∈ S) ∧
      Degree g (k+9) ∧ Index g (k+9) ∧
      ∀ {T : Type} (t : List (T × T)), Sprout t k → ∀ q,
        FreeOf t g q ↔ k+9 ≤ q ∧ ∃ f : ℕ → Fin q, VProper R f := by
  obtain ⟨sg,d,a,u,S,_,sp⟩ := Sharp.transfer h hn
  have eq : bound 5 k = k+9 := by unfold bound; omega
  obtain ⟨dg,ix⟩ := parameters sp d a (by decide) k
  rw [eq] at dg ix
  refine ⟨Tree _ S k,tree_simple sg,tree_finite sp k,dg,ix,?_⟩
  intro T t ht q
  rw [feasible ht sg sp d a (by decide),eq,u]
  exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,by omega,e.2⟩⟩

theorem all_thresholds (k r : ℕ) (hr : k+9 ≤ r) :
    ∃ g : Branch Node k → Branch Node k → Prop, Simple g ∧
      (∃ S : Finset (Branch Node k), ∀ x y, g x y → x ∈ S ∧ y ∈ S) ∧
      Degree g (k+9) ∧ Index g (k+9) ∧
      ∀ {T : Type} (t : List (T × T)), Sprout t k → ∀ q, FreeOf t g q ↔ r ≤ q := by
  obtain ⟨sg,d,a,u,S,_,sp⟩ := fixed (n:=r) (by omega)
  have eq : bound 5 k = k+9 := by unfold bound; omega
  obtain ⟨dg,ix⟩ := parameters sp d a (by decide) k
  rw [eq] at dg ix
  refine ⟨Tree _ S k,tree_simple sg,tree_finite sp k,dg,ix,?_⟩
  intro T t ht q
  rw [feasible ht sg sp d a (by decide),eq,u]
  omega

theorem minimal_targets (ht : Sprout t k) (N : ℕ) :
    ∃ (V : Type) (g : V → V → Prop) (S : Finset V),
      MinimalFor t S g ∧ N < S.card ∧ AtMost g (k+9) := by
  obtain ⟨s,f,d,b,h⟩ := closed (m:=N+1) (by omega)
  have eq : bound 5 k = k+9 := by unfold bound; omega
  rw [← eq]
  exact large ht s f d b (by decide) h (long N)

end Lift
end Sharp
