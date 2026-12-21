import Hausdorff.Sum
namespace HD
variable {α β : Type}

/-- An order code for +∞ is supplied as cap. After a hit the only result
    needed from this row is the old threshold. The first component on
    exhaustion is the minimum clipped to [h,cap] when h ≤ cap. -/
def row (d : α → β → Nat) (cap h : Nat) (x : α) : List β → Nat × Nat
  | [] => (max cap h, 0)
  | y::ys => if d x y < h then (h,1) else
      let p := row d cap h x ys
      (min (d x y) p.1, 1 + p.2)

def scan (d : α → β → Nat) (cap : Nat) (ys : List β) :
    Nat → List α → Nat × Nat
  | h, [] => (h,0)
  | h, x::xs =>
    let p := row d cap h x ys
    let q := scan d cap ys p.1 xs
    (q.1, p.2 + q.2)

variable (d : α → β → Nat) (cap : Nat) (ys : List β)

theorem row_spec (x : α) (h r : Nat) :
    (row d cap h x ys).1 ≤ r ↔ h ≤ r ∧ (cap ≤ r ∨ ∃ y ∈ ys, d x y ≤ r) := by
  induction ys with
  | nil => simp [row]; omega
  | cons y ys ih =>
    simp only [row, List.mem_cons, exists_eq_or_imp]
    by_cases ex : ∃ z ∈ ys, d x z ≤ r <;> split <;> simp [ex] at * <;> omega

theorem scan_spec (xs : List α) (h r : Nat) :
    (scan d cap ys h xs).1 ≤ r ↔
      h ≤ r ∧ ∀ x ∈ xs, (cap ≤ r ∨ ∃ y ∈ ys, d x y ≤ r) := by
  induction xs generalizing h with
  | nil => simp [scan]
  | cons x xs ih =>
    simp only [scan, ih, row_spec, List.forall_mem_cons, and_assoc]

theorem row_short {j h : Nat} (x : α) (len : j ≤ ys.length)
    (short : (row d cap h x ys).2 < j) : ∃ y ∈ ys.take j, d x y < h := by
  induction ys generalizing j with
  | nil => simp at len; omega
  | cons y ys ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [List.take_succ_cons]
      by_cases e : d x y < h
      · exact ⟨y, by simp, e⟩
      simp [row,e] at short
      obtain ⟨z,hz,lt⟩ := ih (by simpa using len) (by omega)
      exact ⟨z,by simp [hz],lt⟩

theorem scan_bound (w : α → Nat) (r : Nat) (xs : List α) (h : Nat)
    (init : h ≤ r)
    (covers : ∀ x ∈ xs, ∃ y ∈ ys, d x y ≤ r)
    (lower : ∀ x ∈ xs, ∀ h' ≤ r, w x ≤ (row d cap h' x ys).2) :
    tot xs w ≤ (scan d cap ys h xs).2 := by
  induction xs generalizing h with
  | nil => simp [scan]
  | cons x xs ih =>
    apply Nat.add_le_add (lower x (by simp) h init)
    exact ih _ ((row_spec ..).mpr ⟨init,Or.inr (covers x (by simp))⟩)
      (fun z hz => covers z (by simp [hz])) (fun z hz => lower z (by simp [hz]))

theorem row_le (x : α) (h : Nat) : (row d cap h x ys).2 ≤ ys.length := by
  induction ys with
  | nil => simp [row]
  | cons y ys ih => simp only [row, List.length_cons]; split <;> simp <;> omega

theorem scan_le (xs : List α) (h : Nat) :
    (scan d cap ys h xs).2 ≤ xs.length * ys.length := by
  induction xs generalizing h with
  | nil => simp [scan]
  | cons x xs ih =>
    simp only [scan, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm (xs.length*_)]
    exact Nat.add_le_add (row_le ..) (ih _)

end HD
