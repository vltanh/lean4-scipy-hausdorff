module

public import Hausdorff.Average

@[expose] public section

namespace HD

def around (x : Nat) := [x - 2, x - 1, x, x + 1, x + 2]

def neighbors (L : Nat) (z : Point) :=
  (around z.cx).flatMap fun x => (around z.cy).map fun y => x + L * y

/-- Cell indices and offsets are unique for each pair of grid coordinates. -/
theorem grid_injective {L R : Nat} {p z : Point} (hp : valid L R p) (hz : valid L R z)
    (hx : R * p.cx + p.dx = R * z.cx + z.dx)
    (hy : R * p.cy + p.dy = R * z.cy + z.dy) : p = z := by
  have unique (a b i j : Nat) (hi : i < R) (hj : j < R) (e : R * a + i = R * b + j) :
      a = b ∧ i = j := by
    have h := congrArg (fun t => t / R) e
    have hr : R > 0 := by omega
    simp only [Nat.mul_add_div hr, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.add_zero] at h
    exact ⟨h, Nat.add_left_cancel (h ▸ e : R * b + i = R * b + j)⟩
  have x := unique _ _ _ _ hp.2.2.1 hz.2.2.1 hx
  have y := unique _ _ _ _ hp.2.2.2 hz.2.2.2 hy
  cases p
  cases z
  exact Point.mk.injEq .. |>.mpr ⟨x.1, y.1, x.2, y.2⟩

theorem same_cell {L R : Nat} {p z : Point} (hp : valid L R p)
    (hz : valid L R z) (eq : label L p = label L z) :
    sqDist R p z ≤ R ^ 2 + R ^ 2 := by
  unfold label at eq
  unfold valid at hp hz
  have hy : p.cy = z.cy := by
    by_cases a : p.cy < z.cy
    · have t := Nat.mul_le_mul_left L a
      rw [Nat.mul_succ] at t
      omega
    by_cases b : z.cy < p.cy
    · have t := Nat.mul_le_mul_left L b
      rw [Nat.mul_succ] at t
      omega
    omega
  rw [hy] at eq
  have hx : p.cx = z.cx := by omega
  unfold sqDist gap
  rw [hx, hy]
  exact Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)

theorem near_axis {a b i j R : Nat} (hi : i < R) (hj : j < R)
    (h : gap (R * a + i) (R * b + j) ^ 2 < R ^ 2 + R ^ 2) : a ∈ around b := by
  have bound : gap (R * a + i) (R * b + j) < R + R := by
    apply Nat.lt_of_not_ge
    intro bad
    have t := Nat.pow_le_pow_left bad 2
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul] at t h
    omega
  unfold gap at bound
  have ab : a ≤ b + 2 := by
    apply Nat.le_of_not_gt
    intro bad
    have t := Nat.mul_le_mul_left R (show b + 3 ≤ a by omega)
    rw [Nat.mul_add, Nat.mul_succ, Nat.mul_succ, Nat.mul_one] at t
    omega
  have ba : b ≤ a + 2 := by
    apply Nat.le_of_not_gt
    intro bad
    have t := Nat.mul_le_mul_left R (show a + 3 ≤ b by omega)
    rw [Nat.mul_add, Nat.mul_succ, Nat.mul_succ, Nat.mul_one] at t
    omega
  simp only [around, List.mem_cons, List.not_mem_nil]
  omega

theorem nearby {L R : Nat} {p z : Point} (hp : valid L R p)
    (hz : valid L R z) (h : sqDist R p z < R ^ 2 + R ^ 2) :
    label L p ∈ neighbors L z := by
  unfold sqDist at h
  exact List.mem_flatMap.mpr ⟨p.cx, near_axis hp.2.2.1 hz.2.2.1 (by omega),
    List.mem_map.mpr ⟨p.cy, near_axis hp.2.2.2 hz.2.2.2 (by omega), rfl⟩⟩

theorem square_realizes {L R : Nat} {x y : List Nat} {A B : List Point}
    (pa : Decorates L R x A) (pb : Decorates L R y B) :
    Realizes 25 x y (squareCost L R A B) :=
  ⟨Point, Point, A, B, sqDist R, _, R ^ 2 + R ^ 2, label L, label L, neighbors L,
    pa.1, pb.1, (fun p hp z hz => same_cell (pa.2 p hp) (pb.2 z hz)),
    (fun p hp z hz => nearby (pa.2 p hp) (pb.2 z hz)), fun _ _ => Nat.le_refl 25, rfl⟩

theorem scale (k : Nat) : cells k = 1600 * 4 ^ k := by
  unfold cells side
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k, Nat.pow_mul]

/-- Dividing by the number of word pairs gives E T ≥ n² / (3200 (13 + 2k)).
    The two functions may see both full words and arbitrarily choose the
    subcell coordinates and ordering of every point. -/
theorem square_lower (k R : Nat) (A B : List Nat → List Nat → List Point)
    (decor : ∀ x ∈ space k, ∀ y ∈ space k,
      Decorates (side k) R x (A x y) ∧ Decorates (side k) R y (B x y)) :
    (size k) ^ 2 * (cells k ^ size k) ^ 2 ≤ 3200 * load k *
      tot (space k) (fun x => tot (space k)
        (fun y => squareCost (side k) R (A x y) (B x y))) := by
  have hq : 0 < cells k := by rw [scale]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have ht : 0 < load k := by unfold load; omega
  have big : 4 * cells k ≤ 2 ^ load k := by
    rw [scale, load, Nat.pow_add, Nat.pow_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right (4 ^ k) (by decide : 4 * 1600 ≤ 2 ^ 13)
  let j := 2 * 4 ^ k
  have fit : 32 * (j * 25) ≤ cells k := by
    rw [scale]; unfold j; omega
  have hj : j ≤ cells k * load k :=
    Nat.le_trans (by rw [scale]; unfold j; omega) (Nat.le_mul_of_pos_right _ ht)
  have h := average_lower hq ht big fit hj
    (fun x y => squareCost (side k) R (A x y) (B x y))
    (fun x hx y hy => square_realizes (decor x hx y hy).1 (decor x hx y hy).2)
  have n : size k = 800 * j * load k := by
    rw [size, scale]; unfold j; rw [← Nat.mul_assoc 800]
  let M := cells k ^ size k
  calc
    _ = (800 * load k) * (size k * j * M * M) := by
      change size k ^ 2 * M ^ 2 = _
      rw [Nat.pow_two, Nat.pow_two, n]; ac_rfl
    _ ≤ _ := by
      apply Nat.le_trans (Nat.mul_le_mul_left (800 * load k) h)
      rw [show 3200 = 800 * 4 by rfl]
      exact Nat.le_of_eq (by unfold space size; ac_rfl)

theorem lattice_ok (k : Nat) {x : List Nat} (hx : x ∈ space k) :
    Decorates (side k) 1 x (lattice (side k) x) := by
  have hp : 0 < side k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  constructor
  · unfold lattice
    rw [List.map_map]
    have E : label (side k) ∘ (fun i => Point.mk (i % side k) (i / side k) 0 0) = id := by
      funext i
      exact Nat.mod_add_div i (side k)
    rw [E, List.map_id]
  · intro p h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hlt := (word_ok hx).2 i hi
    rw [cells, Nat.pow_two] at hlt
    exact ⟨Nat.mod_lt _ hp, (Nat.div_lt_iff_lt_mul hp).mpr hlt, Nat.zero_lt_one, Nat.zero_lt_one⟩

/-- A closed family of finite uniform iid Euclidean counterexamples. -/
theorem lattice_lower (k : Nat) :
    (size k) ^ 2 * (cells k ^ size k) ^ 2 ≤ 3200 * load k *
      tot (space k) (fun x => tot (space k)
        (fun y => squareCost (side k) 1 (lattice (side k) x) (lattice (side k) y))) :=
  square_lower k 1 (fun x _ => lattice (side k) x) (fun _ y => lattice (side k) y)
    (fun _ hx _ hy => ⟨lattice_ok k hx, lattice_ok k hy⟩)

end HD
