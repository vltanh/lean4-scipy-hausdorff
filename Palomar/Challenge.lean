module

public import Std

/-! # Finite work in the directed Hausdorff scan

Each row starts at the beginning of the same target list. A strict hit preserves the
threshold and counts as one test. Distances are natural numbers, including squared
distances on a grid. The cost is the second component of `scan`.
-/

@[expose] public section

namespace HD

variable {α β : Type}

/-- Sum over list positions, including repetitions. -/
def tot {α : Type} (l : List α) (f : α → Nat) := (l.map f).sum

/-- Updated threshold and work for one query. The sentinel `cap` clips the row minimum. -/
def row (d : α → β → Nat) (cap h : Nat) (x : α) : List β → Nat × Nat
  | [] => (max cap h, 0)
  | y :: ys => if d x y < h then (h, 1) else
      let p := row d cap h x ys
      (min (d x y) p.1, 1 + p.2)

/-- Final threshold and total tests, starting from threshold `h` and scanning queries in list order. -/
def scan (d : α → β → Nat) (cap : Nat) (ys : List β) :
    Nat → List α → Nat × Nat
  | h, [] => (h, 0)
  | h, x :: xs =>
    let p := row d cap h x ys
    let q := scan d cap ys p.1 xs
    (q.1, p.2 + q.2)

/-- One-based rank of the first target strictly below `r`, or the list length on a miss. -/
def first (d : α → β → Nat) (r : Nat) (x : α) : List β → Nat
  | [] => 0
  | y :: ys => if d x y < r then 1 else 1 + first d r x ys

/-- Absolute difference of natural numbers. -/
def gap (a b : Nat) := a - b + (b - a)

/-- Query coordinate in the separated line construction. -/
def left (n i : Nat) := (2 * n + 1) * i

/-- Target coordinate displaced from its matching query by `j + 1`. -/
def right (n j : Nat) := (2 * n + 1) * j + j + 1

/-- Cross-distance for the separated line construction of Theorem 9.1. -/
def line (n i j : Nat) := gap (left n i) (right n j)

/-- Cross-distance between the points `4i` and `4j + 1` of the tied line construction. -/
def tied (i j : Nat) := gap (4 * i) (4 * j + 1)

/-- All length-`n` words over labels below `q`, obtained by prepending each possible label. -/
def words (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (words q n).flatMap (fun w => (List.range q).map (fun x => x :: w))

/-- Indicator that label `a` does not occur in `w`. -/
def absent (w : List Nat) (a : Nat) := if a ∈ w then 0 else 1

/-- Number of missing labels below `q`. -/
def holes (q : Nat) (w : List Nat) := tot (List.range q) (absent w)

/-- Ordered pairs of equal labels, including diagonal pairs. -/
def collisions (a : List Nat) := tot a (fun x => a.count x)

/-- An actual scan of decorations of `x` and `y` has cost `work`. Same-cell distances
are at most `r`. Each target admits strict hits below `r` from at most `K` query labels.
All data, including the orders and distances, may depend on both words. -/
def Realizes (K : Nat) (x y : List Nat) (work : Nat) : Prop :=
  ∃ (α β : Type) (A : List α) (B : List β) (d : α → β → Nat)
    (cap r : Nat) (a : α → Nat) (b : β → Nat) (near : β → List Nat),
    (A.map a).Perm x ∧ (B.map b).Perm y ∧
    (∀ p ∈ A, ∀ z ∈ B, a p = b z → d p z ≤ r) ∧
    (∀ p ∈ A, ∀ z ∈ B, d p z < r → a p ∈ near z) ∧
    (∀ z ∈ B, (near z).length ≤ K) ∧
    work = (scan d cap B 0 A).2

/-- A cell index `(cx, cy)` and local offset `(dx, dy)` on a square integer grid. -/
structure Point where
  cx : Nat
  cy : Nat
  dx : Nat
  dy : Nat
  deriving Repr

/-- The cell belongs to the square of side `L` and each local coordinate is below `R`. -/
def valid (L R : Nat) (p : Point) :=
  p.cx < L ∧ p.cy < L ∧ p.dx < R ∧ p.dy < R

/-- Cell number in row-major order. -/
def label (L : Nat) (p : Point) := p.cx + L * p.cy

/-- Squared Euclidean distance after scaling each cell index by `R` and adding its offset. -/
def sqDist (R : Nat) (p z : Point) :=
  gap (R * p.cx + p.dx) (R * z.cx + z.dx) ^ 2 +
  gap (R * p.cy + p.dy) (R * z.cy + z.dy) ^ 2

/-- Tests on the grid, starting at zero with the squared diagonal as sentinel. -/
def squareCost (L R : Nat) (A B : List Point) :=
  (scan (sqDist R) ((L * R) ^ 2 + (L * R) ^ 2) B 0 A).2

/-- A valid cloud whose cell labels are a permutation of the given word. -/
def Decorates (L R : Nat) (x : List Nat) (A : List Point) :=
  (A.map (label L)).Perm x ∧ ∀ p ∈ A, valid L R p

/-- Side of the square in cells at scale `k`. -/
def side (k : Nat) := 40 * 2 ^ k

/-- Size of the cell alphabet. -/
def cells (k : Nat) := (side k) ^ 2

/-- Sample size per cell on average. -/
def load (k : Nat) := 13 + 2 * k

/-- Sample size of each cloud. -/
def size (k : Nat) := cells k * load k

/-- Sample space for the cell labels of one cloud. -/
def space (k : Nat) := words (cells k) (size k)

/-- Decode the labels as lattice points with zero offsets, allowing repetitions. -/
def lattice (L : Nat) (w : List Nat) : List Point :=
  w.map (fun i => ⟨i % L, i / L, 0, 0⟩)

/-- Use the reverse position as horizontal offset and the cloud tag as vertical offset. -/
def sprinkle (L tag : Nat) : List Nat → List Point
  | [] => []
  | x :: xs => ⟨x % L, x / L, xs.length, tag⟩ :: sprinkle L tag xs

end HD

/-!
## Finite scan results

At threshold zero and with a sentinel at least the largest row minimum, the scan returns
the directed Hausdorff distance code. A maximizing query first realizes the sum of first
strict hit ranks. On the line the minimum cost is n(n+1)/2 for the separated example
and n² for the tied example.

For uniform independent words of length n = qt the finite cell bound is E T ≥ nj/4.
On the square, q = (40·2^k)² and t = 13 + 2k give E T ≥ n²/(3200t). The sums clear
the denominator q^(2n). Both orders may use both words. Only the labels are iid in
the disjoint construction. Continuous limits and the permutation mean are outside these statements.
-/

namespace HD.Results

/-! ## Threshold and work -/

theorem scan_spec {α β : Type} (d : α → β → Nat) (cap : Nat) (ys : List β)
    (xs : List α) (h r : Nat) :
    (scan d cap ys h xs).1 ≤ r ↔
      h ≤ r ∧ ∀ x ∈ xs, (cap ≤ r ∨ ∃ y ∈ ys, d x y ≤ r) := by sorry

theorem scan_le {α β : Type} (d : α → β → Nat) (cap : Nat) (ys : List β)
    (xs : List α) (h : Nat) :
    (scan d cap ys h xs).2 ≤ xs.length * ys.length := by sorry

/-! ## Optimal query order for a fixed target list -/

theorem oracle_lower {α β : Type} (d : α → β → Nat)
    (cap r : Nat) (xs : List α) (ys : List β)
    (cov : ∀ x ∈ xs, ∃ y ∈ ys, d x y ≤ r) :
    tot xs (fun x => first d r x ys) ≤ (scan d cap ys 0 xs).2 := by sorry

theorem oracle_attain {α β : Type} (d : α → β → Nat)
    (cap r : Nat) (x : α) (xs : List α) (ys : List β)
    (hc : r ≤ cap) (cov : ∀ z ∈ x :: xs, ∃ y ∈ ys, d z y ≤ r)
    (far : ∀ y ∈ ys, r ≤ d x y) :
    (scan d cap ys 0 (x :: xs)).2 = tot (x :: xs) (fun z => first d r z ys) := by sorry

theorem maximizing_first {α β : Type} (d : α → β → Nat)
    (cap r : Nat) (x : α) (xs zs : List α) (ys : List β)
    (hc : r ≤ cap) (cov : ∀ z ∈ x :: xs, ∃ y ∈ ys, d z y ≤ r)
    (far : ∀ y ∈ ys, r ≤ d x y) (orders : (x :: xs).Perm zs) :
    (scan d cap ys 0 (x :: xs)).2 ≤ (scan d cap ys 0 zs).2 := by sorry

/-! ## Line examples -/

theorem line_tie_free {n i j p q : Nat} (hj : j < n) (hq : q < n)
    (e : line n i j = line n p q) : i = p ∧ j = q := by sorry

theorem line_lower {n : Nat} {A B : List Nat} (cap : Nat)
    (pa : A.Perm (List.range n)) (pb : B.Perm (List.range n)) :
    n * (n + 1) ≤ 2 * (scan (line n) cap B 0 A).2 := by sorry

theorem line_attain (m cap : Nat) (hc : m + 1 ≤ cap) :
    2 * (scan (line (m + 1)) cap (List.range (m + 1)) 0 (m :: List.range m)).2 =
      (m + 1) * (m + 1 + 1) := by sorry

theorem tied_full {n : Nat} {A B : List Nat} (cap : Nat)
    (pa : A.Perm (List.range n)) (pb : B.Perm (List.range n)) :
    (scan tied cap B 0 A).2 = n * n := by sorry

/-! ## Uniform words and occupancy counts -/

theorem mem_words {q n : Nat} {w : List Nat} :
    w ∈ words q n ↔ w.length = n ∧ ∀ x ∈ w, x < q := by sorry

theorem words_nodup (q n : Nat) : (words q n).Nodup := by sorry

theorem word_size (q n : Nat) : (words q n).length = q ^ n := by sorry

theorem missing_total (q n : Nat) : tot (words q n) (holes q) = q * (q - 1) ^ n := by sorry

theorem collision_total (q n : Nat) :
    q * tot (words q n) collisions + n * q ^ n = n * (q + n) * q ^ n := by sorry

/-! ## The finite cell bound -/

theorem charge {q n j K u work : Nat} {x y : List Nat}
    (hx : x ∈ words q n) (hy : y ∈ words q n) (hj : j ≤ n)
    (hw : Realizes K x y work) :
    n * (j * u) ≤ u * work + j * collisions x + j * u * (j * K * u) + n * (j * u) * holes q y := by sorry

theorem average_lower {q t j K : Nat}
    (hq : 0 < q) (ht : 0 < t) (big : 4 * q ≤ 2 ^ t)
    (fit : 32 * (j * K) ≤ q) (hj : j ≤ q * t)
    (cost : List Nat → List Nat → Nat)
    (realized : ∀ x ∈ words q (q * t), ∀ y ∈ words q (q * t), Realizes K x y (cost x y)) :
    (q * t) * j * (q ^ (q * t)) * (q ^ (q * t)) ≤
      4 * tot (words q (q * t)) (fun x => tot (words q (q * t)) (cost x)) := by sorry

/-! ## Square grid and lattice samples -/

theorem grid_injective {L R : Nat} {p z : Point} (hp : valid L R p) (hz : valid L R z)
    (hx : R * p.cx + p.dx = R * z.cx + z.dx)
    (hy : R * p.cy + p.dy = R * z.cy + z.dy) : p = z := by sorry

theorem square_lower (k R : Nat) (A B : List Nat → List Nat → List Point)
    (decor : ∀ x ∈ space k, ∀ y ∈ space k,
      Decorates (side k) R x (A x y) ∧ Decorates (side k) R y (B x y)) :
    (size k) ^ 2 * (cells k ^ size k) ^ 2 ≤ 3200 * load k *
      tot (space k) (fun x => tot (space k)
        (fun y => squareCost (side k) R (A x y) (B x y))) := by sorry

theorem lattice_lower (k : Nat) :
    (size k) ^ 2 * (cells k ^ size k) ^ 2 ≤ 3200 * load k *
      tot (space k) (fun x => tot (space k)
        (fun y => squareCost (side k) 1 (lattice (side k) x) (lattice (side k) y))) := by sorry

/-! ## Disjoint clouds with position-dependent offsets -/

theorem sprinkle_distinct (L tag : Nat) (w : List Nat) :
    (sprinkle L tag w).Nodup := by sorry

theorem sprinkle_disjoint (L : Nat) (w v : List Nat) :
    ∀ p ∈ sprinkle L 0 w, p ∉ sprinkle L 1 v := by sorry

theorem sprinkle_ok (k tag : Nat) (ht : tag ≤ 1) {w : List Nat} (hw : w ∈ space k) :
    Decorates (side k) (size k + 2) w (sprinkle (side k) tag w) := by sorry

theorem distinct_lower (k : Nat) (A B : List Nat → List Nat → List Point)
    (orders : ∀ x ∈ space k, ∀ y ∈ space k,
      (A x y).Perm (sprinkle (side k) 0 x) ∧ (B x y).Perm (sprinkle (side k) 1 y)) :
    (size k) ^ 2 * (cells k ^ size k) ^ 2 ≤ 3200 * load k *
      tot (space k) (fun x => tot (space k)
        (fun y => squareCost (side k) (size k + 2) (A x y) (B x y))) := by sorry

end HD.Results
