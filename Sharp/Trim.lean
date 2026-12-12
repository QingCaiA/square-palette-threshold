import Sharp.Lift

namespace Sharp
open Finset

variable {V T : Type} {g : V → V → Prop} {t : List (T × T)} {d k : ℕ}

/-- The support has no spare vertices. Every strictly smaller simple
subgraph loses the specified property, including after vertex deletion. -/
def MinimalForProperty (P : (V → V → Prop) → Prop) (S : Finset V) (g : V → V → Prop) :=
  (∀ x, x ∈ S ↔ ∃ y, g x y) ∧ Simple g ∧ P g ∧
  ∀ h : V → V → Prop, Simple h → (∀ x y, h x y → g x y) →
    (∃ x y, g x y ∧ ¬ h x y) → ¬ P h

def Minimal (S : Finset V) (g : V → V → Prop) := MinimalForProperty Forces S g

/-- Minimise the number of ordered incidences. No monotonicity of P is needed. -/
theorem trim (P : (V → V → Prop) → Prop) (sg : Simple g)
    (fin : ∃ F : Finset V, ∀ x y, g x y → x ∈ F ∧ y ∈ F) (hp : P g) :
    ∃ (h : V → V → Prop) (S : Finset V),
      MinimalForProperty P S h ∧ ∀ x y, h x y → g x y := by
  classical
  obtain ⟨F,hF⟩ := fin
  let E (h : V → V → Prop) := (F ×ˢ F).filter (fun e => h e.1 e.2)
  let valid (n : ℕ) := ∃ h : V → V → Prop,
    Simple h ∧ (∀ x y, h x y → g x y) ∧ P h ∧ (E h).card = n
  have ex : ∃ n, valid n := ⟨_,g,sg,fun _ _ e => e,hp,rfl⟩
  obtain ⟨h,sh,sub,hh,weight⟩ := Nat.find_spec ex
  refine ⟨h,F.filter (fun x => ∃ y, h x y),⟨?_,sh,hh,?_⟩,sub⟩
  · intro x
    refine ⟨fun e => (mem_filter.mp e).2,?_⟩
    rintro ⟨y,e⟩
    exact mem_filter.mpr ⟨(hF _ _ (sub _ _ e)).1,y,e⟩
  · rintro j sj hj ⟨x,y,e,miss⟩ pj
    have le := Nat.find_min' ex
      (show valid (E j).card from ⟨j,sj,fun a b l => sub a b (hj a b l),pj,rfl⟩)
    rw [← weight] at le
    have inc : E j ⊆ E h := by
      intro p l
      exact mem_filter.mpr ⟨(mem_filter.mp l).1,hj _ _ (mem_filter.mp l).2⟩
    have here : (x,y) ∈ E h := mem_filter.mpr ⟨mem_product.mpr (hF _ _ (sub _ _ e)),e⟩
    rw [← eq_of_subset_of_card_le inc le] at here
    exact miss (mem_filter.mp here).2

theorem large_base (sg : Simple g)
    (fin : ∃ F : Finset V, ∀ x y, g x y → x ∈ F ∧ y ∈ F)
    (deg : Degree g d) (_idx : Index g d) (_hd : 1 ≤ d) (hf : Forces g) {N : ℕ}
    (hl : ∀ (h : V → V → Prop) (S : Finset V), Simple h →
      (∀ x y, h x y → g x y) → (∀ x y, h x y → x ∈ S ∧ y ∈ S) → Forces h → N < S.card) :
    ∃ (G : V → V → Prop) (S : Finset V), Minimal S G ∧ N < S.card ∧ AtMost G d := by
  obtain ⟨G,S,hm,sub⟩ := trim Forces sg fin hf
  have sh := hm.2.1
  refine ⟨G,S,hm,hl G S sh sub ?_ hm.2.2.1,?_⟩
  · exact fun _ _ e => ⟨(hm.1 _).mpr ⟨_,e⟩,(hm.1 _).mpr ⟨_,sh.2 _ _ e⟩⟩
  · exact fun x A hA => deg.1 x A (fun _ h => sub _ _ (hA _ h))

namespace Lift

def MinimalFor (t : List (T × T)) (S : Finset V) (g : V → V → Prop) :=
  MinimalForProperty (ForcesOf t) S g

/-- Every forcing subgraph must have a forcing trace in the base. Counting
the preimage of its support transfers any strict order lower bound. -/
theorem large (ht : Sprout t k) (sg : Simple g)
    (fin : ∃ F : Finset V, ∀ x y, g x y → x ∈ F ∧ y ∈ F)
    (deg : Degree g d) (idx : Index g d) (hd : 1 ≤ d) (hf : Forces g) {N : ℕ}
    (hl : ∀ (h : V → V → Prop) (S : Finset V), Simple h →
      (∀ x y, h x y → g x y) → (∀ x y, h x y → x ∈ S ∧ y ∈ S) → Forces h → N < S.card) :
    ∃ (W : Type) (G : W → W → Prop) (S : Finset W),
      MinimalFor t S G ∧ N < S.card ∧ AtMost G (bound d k) := by
  classical
  obtain ⟨W,H,sh,fh,dh,_,_,force,ι,inj,_,pull⟩ := transfer ht sg fin deg idx hd
  obtain ⟨G,S,hm,sub⟩ := trim (ForcesOf t) sh fh (force.mpr hf)
  refine ⟨W,G,S,hm,?_,fun x A hA => dh.1 x A (fun _ h => sub _ _ (hA _ h))⟩
  obtain ⟨F,hF⟩ := fin
  let A := F.filter (fun x => ι x ∈ S)
  let r (x y : V) := G (ι x) (ι y) ∧ g x y
  have sm := hm.2.1
  have sr : Simple r :=
    ⟨fun x e => sg.1 x e.2,fun _ _ e => ⟨sm.2 _ _ e.1,sg.2 _ _ e.2⟩⟩
  have ss (x y) (e : r x y) : x ∈ A ∧ y ∈ A := by
    have h := hF x y e.2
    exact ⟨mem_filter.mpr ⟨h.1,(hm.1 _).mpr ⟨_,e.1⟩⟩,
      mem_filter.mpr ⟨h.2,(hm.1 _).mpr ⟨_,sm.2 _ _ e.1⟩⟩⟩
  have lo := hl r A sr (fun _ _ e => e.2) ss (pull G sm sub hm.2.2.1)
  exact lt_of_lt_of_le lo (card_le_card_of_injOn ι
    (fun _ hx => (mem_filter.mp hx).2) inj.injOn)

end Lift
end Sharp
