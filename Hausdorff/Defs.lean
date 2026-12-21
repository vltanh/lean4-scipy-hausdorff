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
