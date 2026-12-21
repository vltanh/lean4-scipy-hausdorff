module

public import Hausdorff.Scan

@[expose] public section

namespace HD

def pos (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if x = y then 1 else 1 + pos x ys

theorem rankSum (l : List Nat) (hh : l.Nodup) :
    2 * tot l (fun x => pos x l) = l.length * (l.length + 1) := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨no, nd⟩ := List.nodup_cons.mp hh
    have eq (x : Nat) (hx : x ∈ ys) : pos x (y :: ys) = 1 + pos x ys :=
      ite_eq_right (by intro e; exact no (e ▸ hx))
    have h := ih nd
    rw [tc, teq eq, tadd, tconst, List.length_cons, show pos y (y :: ys) = 1 by simp [pos]]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at h ⊢
    omega

theorem pos_row {d : Nat → Nat → Nat} {h r cap x : Nat} {ys : List Nat}
    (hh : h ≤ r) (only : ∀ y ∈ ys, d x y < r → y = x) :
    pos x ys ≤ (row d cap h x ys).2 := by
  induction ys with
  | nil => simp [pos, row]
  | cons y ys ih =>
    rw [row, pos]
    by_cases hx : x = y
    · rw [ite_eq_left hx]; split <;> simp
    · have hn : ¬ d x y < h := fun l => hx (only y (by simp) (by omega)).symm
      rw [ite_eq_right hx, ite_eq_right hn]
      exact Nat.add_le_add_left (ih fun z hz => only z (by simp [hz])) _

/-- If only matched indices can trigger a break below the final bound,
every pair of permutations costs at least `n * (n + 1) / 2`. -/
theorem matching {n r : Nat} (d : Nat → Nat → Nat) (cap : Nat) {A B : List Nat}
    (pa : A.Perm (List.range n)) (pb : B.Perm (List.range n))
    (small : ∀ i, i < n → d i i ≤ r)
    (far : ∀ i, i < n → ∀ j, j < n → d i j < r → i = j) :
    n * (n + 1) ≤ 2 * (scan d cap B 0 A).2 := by
  have h := scan_bound d cap B (fun x => pos x B) r A 0 (Nat.zero_le _)
    (fun x hx => ⟨x, pb.mem_iff.mpr (pa.mem_iff.mp hx), small x (List.mem_range.mp (pa.mem_iff.mp hx))⟩)
    (fun x hx _ hh => pos_row hh (fun y hy lt => (far x (List.mem_range.mp (pa.mem_iff.mp hx))
      y (List.mem_range.mp (pb.mem_iff.mp hy)) lt).symm))
  have hh := Nat.mul_le_mul_left 2 h
  rw [tperm (pa.trans pb.symm), rankSum _ (pb.symm.nodup List.nodup_range),
      pb.length_eq, List.length_range] at hh
  exact hh

theorem self_line (n i : Nat) : line n i i = i + 1 := by
  unfold line left right gap
  omega

theorem separated {n i j : Nat} (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    n < line n i j := by
  unfold line gap left right
  by_cases h : i < j
  · have a := Nat.mul_le_mul_left (2 * n + 1) h
    rw [Nat.mul_succ] at a
    omega
  · have a := Nat.mul_le_mul_left (2 * n + 1) (show j + 1 ≤ i by omega)
    rw [Nat.mul_succ] at a
    omega

theorem line_tie_free {n i j p q : Nat} (hj : j < n) (hq : q < n)
    (e : line n i j = line n p q) : i = p ∧ j = q := by
  have signs (a b c d : Nat) (h : gap a b = gap c d) :
      a + d = c + b ∨ a + c = b + d := by unfold gap at h; omega
  have space (x y : Nat) (hlt : x < y) : (2 * n + 1) * x + (2 * n + 1) ≤ (2 * n + 1) * y := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left (2 * n + 1) hlt
  have modUnique (a b c d : Nat) (hb : b < 2 * n + 1) (hd : d < 2 * n + 1)
      (h : (2 * n + 1) * a + b = (2 * n + 1) * c + d) : a = c ∧ b = d := by
    by_cases h1 : a < c
    · have := space _ _ h1; omega
    by_cases h2 : c < a
    · have := space _ _ h2; omega
    have h3 : a = c := by omega
    subst a
    omega
  rcases signs _ _ _ _ e with h | h
  · unfold left right at h
    have hh := modUnique (i + q) (q + 1) (p + j) (j + 1) (by omega) (by omega)
      (by simp only [Nat.mul_add]; omega)
    omega
  · unfold left right at h
    have hh := modUnique (i + p) 0 (j + q) (j + q + 2) (by omega) (by omega)
      (by simp only [Nat.mul_add]; omega)
    omega

theorem line_lower {n : Nat} {A B : List Nat} (cap : Nat)
    (pa : A.Perm (List.range n)) (pb : B.Perm (List.range n)) :
    n * (n + 1) ≤ 2 * (scan (line n) cap B 0 A).2 :=
  matching (r := n) _ _ pa pb (fun i hi => by rw [self_line]; omega)
    (fun i hi j hj lt => by
      by_cases h : i = j
      · exact h
      have := separated hi hj h
      omega)

end HD
