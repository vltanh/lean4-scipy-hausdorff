import Hausdorff.Scan

namespace HD

/-- Ordered equal-label pairs, including the diagonal. -/
def collisions (a : List Nat) := tot a (fun x => a.count x)

theorem light (a cells : List Nat) (u : Nat) :
    tot a (fun x => if x ∈ cells ∧ a.count x ≤ u then 1 else 0) ≤ cells.length * u := by
  let flag := fun y x : Nat => if x = y ∧ a.count y ≤ u then 1 else 0
  have budget (y : Nat) : tot a (flag y) ≤ u := by
    by_cases h : a.count y ≤ u
    · simp [flag,h,tcount]
    · simp [flag, h, tconst]
  apply Nat.le_trans (m := tot a (fun x => tot cells (fun y => flag y x)))
  · apply tmono
    intro x _
    split
    · next h => simpa [flag,h.2] using tone h.1 (fun y => flag y x)
    · omega
  · rw [tswap a cells (fun x y => flag y x)]
    exact Nat.le_trans (tmono (g := fun _ => u) fun y _ => budget y)
      (Nat.le_of_eq (tconst cells u))

/-- A deterministic occupancy bound. Labels and the two orders may depend
    on the entire instance. Every distance is a natural number or rank code. -/
theorem grid_order {α β : Type} (A : List α) (B : List β) (d : α → β → Nat)
    (cap r j K u : Nat) (a : α → Nat) (b : β → Nat) (near : β → List Nat)
    (hlen : j ≤ B.length)
    (hcov : ∀ x ∈ A, ∃ y ∈ B, a x = b y)
    (same : ∀ x ∈ A, ∀ y ∈ B, a x = b y → d x y ≤ r)
    (close : ∀ x ∈ A, ∀ y ∈ B, d x y < r → a x ∈ near y)
    (deg : ∀ y ∈ B, (near y).length ≤ K) :
    A.length * (j*u) ≤ u * (scan d cap B 0 A).2 + j * collisions (A.map a) + j * u * (j*K*u) := by
  let cells := (B.take j).flatMap near
  let labels := A.map a
  let slow := fun x => if a x ∈ cells then 0 else j
  have takeMem : ∀ y ∈ B.take j, y ∈ B := by
    intro y hy
    exact (List.take_sublist j B).subset hy
  have card : cells.length ≤ j*K := by
    unfold cells
    rw [List.length_flatMap]
    calc
      tot (B.take j) (fun y => (near y).length) ≤ tot (B.take j) (fun _ => K) :=
        tmono fun y hy => deg y (takeMem y hy)
      _ ≤ j * K := by rw [tconst]; exact Nat.mul_le_mul_right _ (List.length_take_le ..)
  have charged : tot A slow ≤ (scan d cap B 0 A).2 := by
    apply scan_bound d cap B slow r A 0 (Nat.zero_le _)
    · intro x hx
      obtain ⟨y,hy,e⟩ := hcov x hx
      exact ⟨y,hy,same x hx y hy e⟩
    intro x hx h hr
    unfold slow
    split
    · omega
    · next outside =>
      apply Nat.le_of_not_gt
      intro hs
      obtain ⟨y,hy,hd⟩ := row_short d cap B x hlen hs
      exact outside (List.mem_flatMap.mpr ⟨y,hy,close x hx y (takeMem y hy) (by omega)⟩)
  have per (x : α) :
      j*u ≤ u*slow x + j*labels.count (a x) +
        j*u*(if a x ∈ cells ∧ labels.count (a x) ≤ u then 1 else 0) := by
    by_cases z : a x ∈ cells
    · by_cases p : labels.count (a x) ≤ u
      · simp [z,p]
      · have := Nat.mul_le_mul_left j (Nat.le_of_not_ge p)
        omega
    · simp [slow,z,Nat.mul_comm]
  have step := tmono (l := A) (fun x _ => per x)
  simp only [tconst, tadd, tmul] at step
  have mass := light labels cells u
  rw [show labels = A.map a from rfl, tmap] at mass
  have bill := Nat.mul_le_mul_left (j*u) (Nat.le_trans mass (Nat.mul_le_mul_right u card))
  unfold collisions
  rw [tmap]
  exact Nat.le_trans step (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left u charged) _) bill)

end HD
