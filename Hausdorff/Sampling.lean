module

public import Hausdorff.Cells

@[expose] public section

namespace HD

theorem word_step (q n : Nat) (f : List Nat → Nat) :
    tot (words q (n + 1)) f =
    tot (words q n) (fun w => tot (List.range q) (fun x => f (x :: w))) := by
  simp only [words, tflat, tmap]

theorem word_size (q n : Nat) : (words q n).length = q ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.length_flatMap]
    simp only [List.length_map, List.length_range, Nat.pow_succ]
    exact (tconst (words q n) q).trans (by rw [ih])

theorem word_ok {q n : Nat} {w : List Nat} (hw : w ∈ words q n) :
    w.length = n ∧ ∀ x ∈ w, x < q := by
  induction n generalizing w with
  | zero => simp [words] at hw; simp [hw]
  | succ n ih =>
    simp only [words, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    obtain ⟨v, hv, x, hx, rfl⟩ := hw
    obtain ⟨len, bnd⟩ := ih hv
    simp [len, hx]; exact bnd

/-- The enumeration contains precisely the words of the specified length and alphabet. -/
theorem mem_words {q n : Nat} {w : List Nat} :
    w ∈ words q n ↔ w.length = n ∧ ∀ x ∈ w, x < q := by
  refine ⟨word_ok, ?_⟩
  rintro ⟨rfl, h⟩
  induction w with
  | nil => simp [words]
  | cons x xs ih =>
    rw [List.length_cons, words]
    exact List.mem_flatMap.mpr ⟨xs, ih (fun y hy => h y (by simp [hy])),
      List.mem_map.mpr ⟨x, List.mem_range.mpr (h x (by simp)), rfl⟩⟩

/-- Prepending distinct letters gives distinct heads. Different blocks have different tails. -/
theorem words_nodup (q n : Nat) : (words q n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    generalize words q n = W at *
    induction W with
    | nil => simp
    | cons w ws step =>
      obtain ⟨h, hw⟩ := List.nodup_cons.mp ih
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, step hw, ?_⟩
      · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).1) List.nodup_range
      · intro a ha b hb eq
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, hv, hvb⟩ := List.mem_flatMap.mp hb
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hvb
        exact h ((List.cons.inj eq).2.symm ▸ hv)

theorem absent_add (w : List Nat) {a q : Nat} (ha : a < q) :
    tot (List.range q) (fun x => absent (x :: w) a) = (q - 1) * absent w a := by
  have h : tot (List.range q) (fun x => absent (x :: w) a + (if x = a then 1 else 0) * absent w a) =
     tot (List.range q) (fun _ => absent w a) := by
    apply teq; intro x _
    by_cases e : x = a
    · simp [absent, e]
    · simp [absent, Ne.symm e, e]
  rw [tadd, show (fun x => (if x = a then 1 else 0) * absent w a) =
    (fun x => absent w a * (if x = a then 1 else 0)) by funext x; rw [Nat.mul_comm],
    tmul, tcount, count_range ha, Nat.mul_one, tconst, List.length_range] at h
  rw [Nat.sub_mul, Nat.one_mul]
  omega

theorem missing_total (q n : Nat) : tot (words q n) (holes q) = q * (q - 1) ^ n := by
  have each (a : Nat) (ha : a ∈ List.range q) :
      tot (words q n) (fun w => absent w a) = (q - 1) ^ n := by
    induction n with
    | zero => simp [words, absent]
    | succ n ih =>
      rw [word_step]
      simp only [absent_add _ (List.mem_range.mp ha), tmul, ih, Nat.pow_succ]; rw [Nat.mul_comm]
  unfold holes
  rw [tswap, teq each, tconst, List.length_range]

theorem add_collision (x : Nat) (w : List Nat) :
    collisions (x :: w) = collisions w + 1 + 2 * w.count x := by
  unfold collisions
  simp only [tc, List.count_cons, tadd, beq_iff_eq, ite_true]
  rw [show (fun y => if x = y then 1 else 0 : Nat → Nat) =
        (fun y => if y = x then 1 else 0) by funext y; simp [eq_comm], tcount]
  omega

theorem collision_total (q n : Nat) :
    q * tot (words q n) collisions + n * q ^ n = n * (q + n) * q ^ n := by
  induction n with
  | zero => simp [words, collisions]
  | succ n ih =>
    have step : tot (words q (n + 1)) collisions =
        q * tot (words q n) collisions + q ^ n * (q + 2 * n) := by
      rw [word_step]
      have cell (w : List Nat) (hw : w ∈ words q n) :
          tot (List.range q) (fun x => collisions (x :: w)) = q * collisions w + (q + 2 * n) := by
        obtain ⟨len, bnd⟩ := word_ok hw
        simp only [add_collision, tadd, tmul, tconst, countTotal bnd, List.length_range, len,
                    Nat.mul_one, Nat.add_assoc]
      rw [teq cell, tadd, tmul, tconst, word_size]
    rw [step, Nat.pow_succ, Nat.two_mul]
    have h := congrArg (fun z => q * z) ih
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] at h ⊢
    omega

theorem collision_perm {w s : List Nat} (h : w.Perm s) : collisions w = collisions s := by
  unfold collisions
  rw [tperm h]
  exact teq fun x _ => h.count_eq x

end HD
