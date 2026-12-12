import Sharp.LiftExact
import Sharp.Spectrum

namespace Sharp.Lift

/-- Surjective avoidance on the very same tree extension for every target
obtained by exactly k leaf additions. -/
theorem lifted_interval {n : ℕ} (hn : 5 ≤ n)
    (S : Finset Node) (sp : ∀ x y, W n x y → x ∈ S ∧ y ∈ S)
    {T : Type} {t : List (T × T)} {k : ℕ} (ht : Sprout t k) (q : ℕ) :
    ExactOf t (Tree (W n) S k) q ↔
      max n (k+9) ≤ q ∧ q ≤ n+20*n*n + newEdges S k := by
  obtain ⟨sg,d,ix,_⟩ := fixed hn
  rw [exact_lift ht sg sp d ix (by decide),show bound 5 k = k+9 by unfold bound; omega]
  constructor
  · rintro ⟨lo,a,ha,u,hi⟩
    have := (full_spectrum hn a).mp u
    omega
  · rintro ⟨lo,hi⟩
    let a := min q (n+20*n*n)
    have h : n ≤ a ∧ a ≤ n+20*n*n := by unfold a; omega
    exact ⟨by omega,a,min_le_left ..,(full_spectrum hn a).mpr h,by unfold a; omega⟩

end Sharp.Lift
