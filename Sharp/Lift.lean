import Sharp.LiftTarget
import Sharp.LiftColour

namespace Sharp.Lift

variable {T V C : Type} {t : List (T × T)} {g : V → V → Prop} {S : Finset V}
  {k d q : ℕ}

/-- Forcing in a subgraph survives restriction to the original vertices. -/
theorem project (ht : Sprout t k) (sg : Simple g)
    (h : Branch V k → Branch V k → Prop) (sh : Simple h)
    (sub : ∀ x y, h x y → Tree g S k x y) (hf : ForcesOf t h) :
    Forces (fun x y => h (root k x) (root k y) ∧ g x y) := by
  let g' (x y : V) := h (root k x) (root k y) ∧ g x y
  have sg' : Simple g' :=
    ⟨fun x a => sg.1 x a.2,fun _ _ a => ⟨sh.2 _ _ a.1,sg.2 _ _ a.2⟩⟩
  have inc {x y} (e : h x y) : Tree g' S k x y := by
    rcases sub _ _ e with ⟨a,b,rfl,rfl,ga⟩|l|r
    · exact core ⟨e,ga⟩
    · exact Or.inr (Or.inl l)
    · exact Or.inr (Or.inr r)
  intro C c hc hs
  obtain ⟨p,hp,hps⟩ := unrestricted sg' hc hs S k
  have ph : Proper h p :=
    ⟨fun e => hp.sym (inc e),fun e f => hp.inj (inc e) (inc f)⟩
  have sp : Safe h p :=
    fun _ _ _ _ a b d e => hps (inc a) (inc b) (inc d) (inc e)
  exact safe_avoids ht sp (hf _ p ph)

theorem forced (ht : Sprout t k) (sg : Simple g)
    (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S) :
    ForcesOf t (Tree g S k) ↔ Forces g := by
  constructor
  · intro hf C c hp hs
    obtain ⟨p,pp,ps⟩ := unrestricted sg hp hs S k
    exact safe_avoids ht ps (hf _ p pp)
  · intro hf C c hp
    by_contra hn
    have hr : Proper g (fun x y => c (root k x) (root k y)) :=
      ⟨fun a => hp.sym (core a),fun a b e => root_inj (hp.inj (core a) (core b) e)⟩
    exact hf _ _ hr (retract ht sg sp hp hn)

theorem feasible (ht : Sprout t k) (sg : Simple g)
    (sp : ∀ x y, g x y → x ∈ S ∧ y ∈ S) (deg : Degree g d)
    (idx : Index g d) (hd : 1 ≤ d) (q : ℕ) :
    FreeOf t (Tree g S k) q ↔ bound d k ≤ q ∧ Free g q := by
  constructor
  · rintro ⟨p,hp,hn⟩
    have hr : Proper g (fun x y => p (root k x) (root k y)) :=
      ⟨fun a => hp.sym (core a),fun a b e => root_inj (hp.inj (core a) (core b) e)⟩
    exact ⟨(parameters sp deg idx hd k).2.2 p hp,_,hr,retract ht sg sp hp hn⟩
  · rintro ⟨hq,c,hc,hs⟩
    obtain ⟨p,hp,he⟩ := extend hc sp deg.1 hd hq
    refine ⟨p,hp,safe_avoids ht (tree_safe sg ?_)⟩
    have eq : (fun x y => p (root k x) (root k y)) = c := funext (fun x => funext (he x))
    rw [eq]
    exact hs

/-- Simultaneous transfer for all targets grown from a square by k leaf additions.
The single host works for the entire family, independently of the order of attachment. -/
theorem transfer (ht : Sprout t k) (sg : Simple g)
    (fin : ∃ S : Finset V, ∀ x y, g x y → x ∈ S ∧ y ∈ S)
    (deg : Degree g d) (idx : Index g d) (hd : 1 ≤ d) :
    ∃ (W : Type) (G : W → W → Prop), Simple G ∧
      (∃ F : Finset W, ∀ x y, G x y → x ∈ F ∧ y ∈ F) ∧
      Degree G (bound d k) ∧ Index G (bound d k) ∧
      (∀ q, FreeOf t G q ↔ bound d k ≤ q ∧ Free g q) ∧
      (ForcesOf t G ↔ Forces g) ∧
      ∃ ι : V → W, Function.Injective ι ∧ (∀ x y, g x y → G (ι x) (ι y)) ∧
        ∀ (h : W → W → Prop), Simple h → (∀ x y, h x y → G x y) → ForcesOf t h →
          Forces (fun x y => h (ι x) (ι y) ∧ g x y) := by
  obtain ⟨S,sp⟩ := fin
  obtain ⟨dg,ix⟩ := parameters sp deg idx hd k
  exact ⟨Branch V k,Tree g S k,tree_simple sg,tree_finite sp k,dg,ix,
    feasible ht sg sp deg idx hd,forced ht sg sp,root k,root_inj,
    fun _ _ a => core a,project ht sg⟩

end Sharp.Lift
