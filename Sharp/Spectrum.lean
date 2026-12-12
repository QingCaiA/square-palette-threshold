import Sharp.Refine
import Sharp.Cap

namespace Sharp
open Finset

variable {n q : ℕ} {P : Ports} {c : Node → Node → Fin q}

private noncomputable def left (a : Fin 5) : Fin 10 := if a=4 then 0 else 1
private noncomputable def right (a : Fin 5) : Fin 10 :=
  if a=4 then 9 else if a=0 then 0 else if a=1 then 3 else if a=2 then 4 else 5

private theorem side (a : Fin 5) :
    Edge (left a) (right a) ∧ kind (left a) (right a) ≠ 0 := by
  fin_cases a <;> decide

private theorem sides : ∀ a b, kind (left a) (right a) = kind (left b) (right b) →
    left a = left b ∧ (right a = right b → a=b) := by decide +kernel

private abbrev Rep (n : ℕ) := (Fin n) ⊕ (Fin n × Fin (4*n) × Fin 5)

private noncomputable def point (P : Ports) : Rep n → Node × Node :=
  Sum.elim (fun i => (loc P i 0 4,loc P i 0 5))
    (fun p => (loc P p.1 p.2.1 (left p.2.2),loc P p.1 p.2.1 (right p.2.2)))

private lemma edge_rep (x : Rep n) : G (box n) P (point P x).1 (point P x).2 := by
  rcases x with i|⟨i,k,a⟩
  · exact cell (show box n i 0 from ⟨i.isLt,by have := i.isLt; omega⟩) (show Edge 4 5 by decide)
  · exact cell (show box n i k from ⟨i.isLt,k.isLt⟩) (side a).1

private lemma witness_inj (p : Proper (G (box n) P) c) :
    Function.Injective (fun x : Rep n => splitColour c (point P x).1 (point P x).2) := by
  intro x y h
  have ht := congrArg Prod.snd h
  have hc := congrArg Prod.fst h
  change tag (point P x).1 (point P x).2 = tag (point P y).1 (point P y).2 at ht
  have main (i : Fin n) :
      tag (loc P i 0 4) (loc P i 0 5) = (0,i.val,0) := rfl
  have alt (i : Fin n) (k : Fin (4*n)) (a : Fin 5) :
      tag (loc P i k (left a)) (loc P i k (right a)) =
        (kind (left a) (right a),i.val,k.val+1) := by
    rw [(marked P i k _ _ (side a).1).1]
    simp [stamp,(side a).2]
  rcases x with i|⟨i,k,a⟩ <;> rcases y with j|⟨j,l,b⟩ <;>
    simp only [point,Sum.elim_inl,Sum.elim_inr,main,alt,Prod.mk.injEq] at ht
  · exact congrArg Sum.inl (Fin.ext ht.2.1)
  · exact ((side b).2 ht.1.symm).elim
  · exact ((side a).2 ht.1).elim
  · obtain ⟨h1,h2⟩ := sides a b ht.1
    have ij : i=j := Fin.ext ht.2.1
    have kl : k=l := Fin.ext (Nat.succ.inj ht.2.2)
    subst j l
    change c (loc P i k (left a)) (loc P i k (right a)) =
      c (loc P i k (left b)) (loc P i k (right b)) at hc
    have act : box n i k := ⟨i.isLt,k.isLt⟩
    have e := cell (P:=P) act (side b).1
    rw [← h1] at e hc
    have ab := h2 (loc_inj P i k (p.inj (cell act (side a).1) e hc))
    rw [ab]

/-- Exact spectrum, with every label required to occur on an edge. -/
theorem spectrum {R : Sites} (h : Input R n) (hn : 0 < n) (q : ℕ) :
    Exact (board R n) q ↔ 5 ≤ q ∧ (∃ t : ℕ → Fin q, VProper R t) ∧ q ≤ n+20*n*n := by
  obtain ⟨_,_,_,u,S,_,sp⟩ := transfer h hn
  constructor
  · intro he
    have up := cap he
    obtain ⟨c,p,s,_⟩ := he
    have a := (u q).mp ⟨c,p,s⟩
    exact ⟨a.1,a.2,up⟩
  rintro ⟨hq,⟨t,ht⟩,hmax⟩
  obtain ⟨c,p,_,_,F,B,m⟩ := extension h hq t ht
  refine interpolate p (split_proper p) (split_safe m)
    (fun _ _ _ _ _ _ e => congrArg Prod.fst e) ⟨S,sp⟩ ?_
  let P := pin (turn R)
  let f := fun x : Rep n => splitColour c (point P x).1 (point P x).2
  refine ⟨univ.image f,?_,?_⟩
  · rw [card_image_of_injective _ (witness_inj p),card_univ]
    simp only [Rep,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact hmax.trans (le_of_eq (by rw [show (20:ℕ)=4*5 by rfl]; ac_rfl))
  · intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact ⟨_,_,edge_rep x,rfl⟩

theorem full_spectrum (hn : 5 ≤ n) (q : ℕ) :
    Exact (W n) q ↔ n ≤ q ∧ q ≤ n+20*n*n := by
  have h := (fixed hn).2.2.2.1 q
  have b := (transfer (full_input n) (by omega)).2.2.2.1 q
  rw [W] at h ⊢
  rw [spectrum (full_input n) (by omega),← and_assoc,← b,h]

end Sharp
