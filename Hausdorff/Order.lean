import Hausdorff.Line
namespace HD
variable {α β : Type} (d : α → β → Nat)

/-- First strict hit at a frozen threshold. Misses cost the list length. -/
def first (r : Nat) (x : α) : List β → Nat
  | [] => 0
  | y :: ys => if d x y < r then 1 else 1 + first r x ys

theorem row_first (cap r : Nat) (x : α) (ys : List β) :
    (row d cap r x ys).2 = first d r x ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : d x y < r <;> simp [row,first,e,ih]

theorem first_anti {h r : Nat} (x : α) (ys : List β) (hr : h ≤ r) :
    first d r x ys ≤ first d h x ys := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    simp only [first]
    split <;> split <;> omega

theorem first_full (r : Nat) (x : α) (ys : List β)
    (far : ∀ y ∈ ys, r ≤ d x y) : first d r x ys = ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [first,if_neg (Nat.not_lt.mpr (far y (by simp))),
        ih (fun z hz => far z (by simp [hz])),List.length_cons,Nat.add_comm]

theorem row_lock (cap r h : Nat) (x : α) (ys : List β)
    (hc : r ≤ cap) (hh : h ≤ r)
    (near : ∃ y ∈ ys, d x y ≤ r)
    (fixed : h = r ∨ ∀ y ∈ ys, r ≤ d x y) : (row d cap h x ys).1 = r := by
  apply Nat.le_antisymm ((row_spec ..).mpr ⟨hh,Or.inr near⟩)
  let t := (row d cap h x ys).1
  have h0 : h ≤ t ∧ (cap ≤ t ∨ ∃ y ∈ ys, d x y ≤ t) :=
    (row_spec ..).mp (Nat.le_refl _)
  change r ≤ t
  rcases fixed with e | far
  · omega
  rcases h0.2 with upper | ⟨y,hy,small⟩
  · omega
  exact Nat.le_trans (far y hy) small

/-- Once the true threshold is known, the scan is a sum of first-hit costs. -/
theorem locked (cap r : Nat) (xs : List α) (ys : List β)
    (hc : r ≤ cap) (cov : ∀ x ∈ xs, ∃ y ∈ ys, d x y ≤ r) :
    (scan d cap ys r xs).2 = tot xs (fun x => first d r x ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scan,tc]
    have e := row_lock d cap r r x ys hc (Nat.le_refl _) (cov x (by simp)) (Or.inl rfl)
    simp only [e,row_first,ih (fun z hz => cov z (by simp [hz]))]

theorem oracle_lower (cap r : Nat) (xs : List α) (ys : List β)
    (cov : ∀ x ∈ xs, ∃ y ∈ ys, d x y ≤ r) :
    tot xs (fun x => first d r x ys) ≤ (scan d cap ys 0 xs).2 := by
  apply scan_bound d cap ys _ r xs _ (Nat.zero_le _) cov
  intro x _ h hh
  rw [row_first]
  exact first_anti d x ys hh

/-- Any maximizing query in first position attains the lower bound, with ties. -/
theorem oracle_attain (cap r : Nat) (x : α) (xs : List α) (ys : List β)
    (hc : r ≤ cap) (cov : ∀ z ∈ x :: xs, ∃ y ∈ ys, d z y ≤ r)
    (far : ∀ y ∈ ys, r ≤ d x y) :
    (scan d cap ys 0 (x :: xs)).2 = tot (x :: xs) (fun z => first d r z ys) := by
  have e := row_lock d cap r 0 x ys hc (Nat.zero_le _)
    (cov x (by simp)) (Or.inr far)
  simp only [scan,tc,e,row_first,first_full d r x ys far,
    first_full d 0 x ys (fun _ _ => Nat.zero_le _),
    locked d cap r xs ys hc (fun z hz => cov z (by simp [hz]))]

theorem maximizing_first (cap r : Nat) (x : α) (xs zs : List α) (ys : List β)
    (hc : r ≤ cap) (cov : ∀ z ∈ x :: xs, ∃ y ∈ ys, d z y ≤ r)
    (far : ∀ y ∈ ys, r ≤ d x y) (orders : (x :: xs).Perm zs) :
    (scan d cap ys 0 (x :: xs)).2 ≤ (scan d cap ys 0 zs).2 := by
  rw [oracle_attain d cap r x xs ys hc cov far,tperm orders]
  exact oracle_lower d cap r zs ys (fun z hz => cov z (orders.mem_iff.mpr hz))

end HD

namespace HD

def tied (i j : Nat) := gap (4*i) (4*j+1)

/-- The disjoint tied example attains the absolute maximum under every order. -/
theorem tied_full {n : Nat} {A B : List Nat} (cap : Nat)
    (pa : A.Perm (List.range n)) (pb : B.Perm (List.range n)) :
    (scan tied cap B 0 A).2 = n*n := by
  have cov (x : Nat) (hx : x ∈ A) : ∃ y ∈ B, tied x y ≤ 1 :=
    ⟨x,pb.mem_iff.mpr (pa.mem_iff.mp hx),by unfold tied gap; omega⟩
  have e : (fun x => first tied 1 x B) = (fun _ => B.length) := by
    funext x
    exact first_full _ _ _ _ (fun y _ => by unfold tied gap; omega)
  have lower := oracle_lower tied cap 1 A B cov
  have upper := scan_le tied cap B A 0
  rw [e,tconst,pa.length_eq,pb.length_eq,List.length_range] at lower
  rw [pa.length_eq,pb.length_eq,List.length_range] at upper
  exact Nat.le_antisymm upper lower

/-- On the tie-free family the row of largest index first and targets
    in increasing order attain the bound. -/
theorem line_attain (m cap : Nat) (hc : m+1 ≤ cap) :
    2 * (scan (line (m+1)) cap (List.range (m+1)) 0 (m :: List.range m)).2 =
      (m+1)*(m+1+1) := by
  let B := List.range (m+1)
  have perm : (m :: List.range m).Perm B := by
    unfold B
    rw [List.range_succ]
    exact (List.perm_append_singleton _ _).symm
  have cov (x : Nat) (hx : x ∈ m :: List.range m) : ∃ y ∈ B, line (m+1) x y ≤ m+1 := by
    have hb := perm.mem_iff.mp hx
    exact ⟨x,hb,by rw [self_line]; exact List.mem_range.mp hb⟩
  have far (y : Nat) (hy : y ∈ B) : m+1 ≤ line (m+1) m y := by
    by_cases e : m = y
    · rw [← e,self_line]; exact Nat.le_refl _
    exact Nat.le_of_lt (separated (Nat.lt_succ_self _) (List.mem_range.mp hy) e)
  have eq (x : Nat) (hx : x ∈ B) :
      first (line (m+1)) (m+1) x B = pos x B := by
    have xlt : x < m+1 := List.mem_range.mp hx
    by_cases e : x = m
    · subst x
      rw [first_full _ _ _ _ far]
      have last (ys : List Nat) (notin : m ∉ ys) : pos m (ys ++ [m]) = (ys ++ [m]).length := by
        induction ys with
        | nil => simp [pos]
        | cons y ys ih =>
          simp at notin
          rw [List.cons_append,pos,if_neg notin.1, ih notin.2,List.length_cons,Nat.add_comm]
      unfold B
      rw [List.range_succ,last _ (by simp)]
    have hit (ys : List Nat) (ok : ∀ y ∈ ys, y < m+1) :
        first (line (m+1)) (m+1) x ys = pos x ys := by
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        rw [pos,first]
        by_cases he : x = y
        · rw [if_pos he,← he,self_line,if_pos (by omega)]
        · have hv := separated xlt (ok y (by simp)) he
          rw [if_neg he,if_neg (by omega),ih (fun z hz => ok z (by simp [hz]))]
    exact hit B (fun y hy => List.mem_range.mp hy)
  rw [oracle_attain _ cap (m+1) _ _ B hc cov far,tperm perm,teq eq,
      rankSum B List.nodup_range]
  simp [B]

end HD
