import Sharp.Base

namespace Sharp

/- A table indexed by the phase modulo four. The four entries on each
   line are the four successive phases for b = true. When b = false
   only entries one and four are needed. -/
private noncomputable def stripe (r : Fin 4) (b : Bool) (A B C D : Fin 5) : Fin 5 :=
  if r = 0 then A else if r = 1 then (if b then B else D)
  else if r = 2 then (if b then C else A) else D

private noncomputable def lookup (r : Fin 4) (b u : Bool) (e : ℕ) : Fin 5 :=
  let p := stripe r b
  if e = 1 then p 1 1 2 3 else
  if e = 2 then p 2 4 3 4 else
  if e = 13 then p 2 3 4 4 else
  if e = 14 then p 3 4 3 1 else
  if e = 15 then p 4 2 1 2 else
  if e = 23 then p 3 1 2 1 else
  if e = 24 then p 1 3 4 3 else
  if e = 26 then p 4 2 1 2 else
  if e = 47 then p 4 2 1 2 else
  if e = 56 then p 1 3 4 3 else
  if e = 8 then p 3 3 4 1 else
  if e = 38 then p 1 4 3 3 else
  if e = 9 then p 4 2 1 2 else
  if e = 89 ∧ r = 2 ∧ u = true then 2 else 0

private noncomputable def entry (r : Fin 4) (b u : Bool) (x y : Fin 10) : Fin 5 :=
  lookup r b u (10 * min x.val y.val + max x.val y.val)

private noncomputable def phase (k : ℕ) : Fin 4 := ⟨k % 4, by omega⟩

noncomputable def paint (k : ℕ) (b u : Bool) (x y : Fin 10) : Fin 5 :=
  entry (phase k) b u x y

-- The one-sided inclusion below suffices for exhaustive local checks.
private noncomputable def nbr (x : Fin 10) : List (Fin 10) :=
  if x = 0 then [1,2,3,8,9] else
  if x = 1 then [0,2,3,4,5] else
  if x = 2 then [0,1,3,4,6] else
  if x = 3 then [0,1,2,8] else
  if x = 4 then [1,2,5,7] else
  if x = 5 then [1,4,6] else
  if x = 6 then [2,5,7] else
  if x = 7 then [4,6] else
  if x = 8 then [0,3,9] else
  [0,8]

private theorem cover : ∀ x y, Edge x y → y ∈ nbr x := by
  decide +kernel

private theorem distinct :
    ∀ r b u x, ∀ y ∈ nbr x, ∀ z ∈ nbr x, entry r b u x y = entry r b u x z → y = z := by
  decide +kernel

theorem table_proper (k b u) : Proper Edge (paint k b u) where
  sym := by
    intro x y _
    unfold paint entry
    rw [min_comm, max_comm]
  inj := by
    intro x y z hy hz
    exact distinct (phase k) b u x y (cover x y hy) z (cover x z hz)

/-- Class 0 is transmitted, class 1 is private to edge 09 and
class 2 holds the other local auxiliary colours. -/
noncomputable def kind (a b : Fin 10) : ℕ :=
  let n := 10 * min a.val b.val + max a.val b.val
  if n = 9 then 1 else if n ∈ [3,12,45,67,89] then 0 else 2

set_option synthInstance.maxSize 2048 in
private theorem squares :
    ∀ r b x, ∀ y ∈ nbr x, ∀ z ∈ nbr y, x ≠ z → ∀ w ∈ nbr z, y ≠ w → x ∈ nbr w →
      (entry r b false x y = entry r b false z w ∧ kind x y = kind z w) ∨
      (entry r b false y z = entry r b false w x ∧ kind y z = kind w x) := by
  decide +kernel

theorem marked_safe (k b) : Safe Edge (fun x y => (paint k b false x y, kind x y)) := by
  intro x y z w xy yz zw wx xz yw
  simp only [Prod.mk.injEq]
  exact squares (phase k) b x y (cover x y xy) z (cover y z yz) xz w (cover z w zw) yw
    (cover w x wx)

theorem table_safe (k b) : Safe Edge (paint k b false) := by
  intro x y z w a c d e m n
  exact ((marked_safe k b) a c d e m n).imp (congrArg Prod.fst) (congrArg Prod.fst)

theorem table_seam (k b u) : paint k b u 4 5 = 0 ∧ paint k b u 6 7 = 0 := by
  have hh : ∀ r b u, entry r b u 4 5 = 0 ∧ entry r b u 6 7 = 0 := by decide +kernel
  exact hh (phase k) b u

theorem table_tip (k b u) (h : k % 4 = 2) :
    paint k b u 9 0 = (if b then 1 else 4) ∧ paint k b u 9 8 = (if u then 2 else 0) := by
  have hh : ∀ b u : Bool, entry 2 b u 9 0 = (if b then 1 else 4) ∧
      entry 2 b u 9 8 = (if u then 2 else 0) := by decide +kernel
  unfold paint
  rw [show phase k = 2 from Fin.ext h]
  exact hh b u

private noncomputable def step (r : Fin 4) : Fin 4 := ⟨(r.val + 1) % 4, by omega⟩

set_option synthInstance.maxSize 1024 in
private theorem joins :
    ∀ r b d u v, (r.val = 1 → b = d) → ∀ a ∈ ([4,5] : List (Fin 10)), ∀ x ∈ nbr a,
      ∀ y ∈ nbr (if a = 4 then 7 else 6),
      entry r b u a x = entry (step r) d v (if a = 4 then 7 else 6) y →
      (x = 4 ∧ y = 7) ∨ (x = 5 ∧ y = 6) := by
  decide +kernel

/-- Adjacent tables can meet in the same colour only on the shared edge. -/
theorem table_fit (k : ℕ) (b d u v : Bool) (hb : k % 4 = 1 → b = d) (a x y : Fin 10)
    (ha : a = 4 ∨ a = 5) (hx : Edge a x) (hy : Edge (if a = 4 then 7 else 6) y)
    (eq : paint k b u a x = paint (k+1) d v (if a = 4 then 7 else 6) y) :
    (x = 4 ∧ y = 7) ∨ (x = 5 ∧ y = 6) := by
  have hs : phase (k+1) = step (phase k) := by
    apply Fin.ext
    change (k+1) % 4 = (k % 4 + 1) % 4
    omega
  unfold paint at eq
  rw [hs] at eq
  exact joins (phase k) b d u v hb a (by simpa using ha) x (cover a x hx) y (cover _ y hy) eq

end Sharp
