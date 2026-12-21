module

public import Hausdorff

/-! # Finite work bounds for the directed Hausdorff scan -/

public section

namespace HD.Results

/-! ## Threshold and work -/

theorem scan_spec {α β : Type} (d : α → β → Nat) (cap : Nat) (ys : List β)
    (xs : List α) (h r : Nat) :
    (scan d cap ys h xs).1 ≤ r ↔
      h ≤ r ∧ ∀ x ∈ xs, (cap ≤ r ∨ ∃ y ∈ ys, d x y ≤ r) :=
  HD.scan_spec d cap ys xs h r

theorem scan_le {α β : Type} (d : α → β → Nat) (cap : Nat) (ys : List β)
    (xs : List α) (h : Nat) :
    (scan d cap ys h xs).2 ≤ xs.length * ys.length :=
  HD.scan_le d cap ys xs h

/-! ## Optimal query order for a fixed target list -/

theorem oracle_lower {α β : Type} (d : α → β → Nat)
    (cap r : Nat) (xs : List α) (ys : List β)
    (cov : ∀ x ∈ xs, ∃ y ∈ ys, d x y ≤ r) :
    tot xs (fun x => first d r x ys) ≤ (scan d cap ys 0 xs).2 :=
  HD.oracle_lower d cap r xs ys cov

theorem oracle_attain {α β : Type} (d : α → β → Nat)
    (cap r : Nat) (x : α) (xs : List α) (ys : List β)
    (hc : r ≤ cap) (cov : ∀ z ∈ x :: xs, ∃ y ∈ ys, d z y ≤ r)
    (far : ∀ y ∈ ys, r ≤ d x y) :
    (scan d cap ys 0 (x :: xs)).2 = tot (x :: xs) (fun z => first d r z ys) :=
  HD.oracle_attain d cap r x xs ys hc cov far

theorem maximizing_first {α β : Type} (d : α → β → Nat)
    (cap r : Nat) (x : α) (xs zs : List α) (ys : List β)
    (hc : r ≤ cap) (cov : ∀ z ∈ x :: xs, ∃ y ∈ ys, d z y ≤ r)
    (far : ∀ y ∈ ys, r ≤ d x y) (orders : (x :: xs).Perm zs) :
    (scan d cap ys 0 (x :: xs)).2 ≤ (scan d cap ys 0 zs).2 :=
  HD.maximizing_first d cap r x xs zs ys hc cov far orders

/-! ## Line examples -/

theorem line_tie_free {n i j p q : Nat} (hj : j < n) (hq : q < n)
    (e : line n i j = line n p q) : i = p ∧ j = q :=
  HD.line_tie_free hj hq e

theorem line_lower {n : Nat} {A B : List Nat} (cap : Nat)
    (pa : A.Perm (List.range n)) (pb : B.Perm (List.range n)) :
    n * (n + 1) ≤ 2 * (scan (line n) cap B 0 A).2 :=
  HD.line_lower cap pa pb

theorem line_attain (m cap : Nat) (hc : m + 1 ≤ cap) :
    2 * (scan (line (m + 1)) cap (List.range (m + 1)) 0 (m :: List.range m)).2 =
      (m + 1) * (m + 1 + 1) :=
  HD.line_attain m cap hc

theorem tied_full {n : Nat} {A B : List Nat} (cap : Nat)
    (pa : A.Perm (List.range n)) (pb : B.Perm (List.range n)) :
    (scan tied cap B 0 A).2 = n * n :=
  HD.tied_full cap pa pb

/-! ## Uniform words and occupancy counts -/

theorem mem_words {q n : Nat} {w : List Nat} :
    w ∈ words q n ↔ w.length = n ∧ ∀ x ∈ w, x < q :=
  HD.mem_words

theorem words_nodup (q n : Nat) : (words q n).Nodup :=
  HD.words_nodup q n

theorem word_size (q n : Nat) : (words q n).length = q ^ n :=
  HD.word_size q n

theorem missing_total (q n : Nat) : tot (words q n) (holes q) = q * (q - 1) ^ n :=
  HD.missing_total q n

theorem collision_total (q n : Nat) :
    q * tot (words q n) collisions + n * q ^ n = n * (q + n) * q ^ n :=
  HD.collision_total q n

/-! ## The finite cell bound -/

theorem charge {q n j K u work : Nat} {x y : List Nat}
    (hx : x ∈ words q n) (hy : y ∈ words q n) (hj : j ≤ n)
    (hw : Realizes K x y work) :
    n * (j * u) ≤ u * work + j * collisions x + j * u * (j * K * u) + n * (j * u) * holes q y :=
  HD.charge hx hy hj hw

theorem average_lower {q t j K : Nat}
    (hq : 0 < q) (ht : 0 < t) (big : 4 * q ≤ 2 ^ t)
    (fit : 32 * (j * K) ≤ q) (hj : j ≤ q * t)
    (cost : List Nat → List Nat → Nat)
    (realized : ∀ x ∈ words q (q * t), ∀ y ∈ words q (q * t), Realizes K x y (cost x y)) :
    (q * t) * j * (q ^ (q * t)) * (q ^ (q * t)) ≤
      4 * tot (words q (q * t)) (fun x => tot (words q (q * t)) (cost x)) :=
  HD.average_lower hq ht big fit hj cost realized

/-! ## Square grid and lattice samples -/

theorem grid_injective {L R : Nat} {p z : Point} (hp : valid L R p) (hz : valid L R z)
    (hx : R * p.cx + p.dx = R * z.cx + z.dx)
    (hy : R * p.cy + p.dy = R * z.cy + z.dy) : p = z :=
  HD.grid_injective hp hz hx hy

theorem square_lower (k R : Nat) (A B : List Nat → List Nat → List Point)
    (decor : ∀ x ∈ space k, ∀ y ∈ space k,
      Decorates (side k) R x (A x y) ∧ Decorates (side k) R y (B x y)) :
    (size k) ^ 2 * (cells k ^ size k) ^ 2 ≤ 3200 * load k *
      tot (space k) (fun x => tot (space k)
        (fun y => squareCost (side k) R (A x y) (B x y))) :=
  HD.square_lower k R A B decor

theorem lattice_lower (k : Nat) :
    (size k) ^ 2 * (cells k ^ size k) ^ 2 ≤ 3200 * load k *
      tot (space k) (fun x => tot (space k)
        (fun y => squareCost (side k) 1 (lattice (side k) x) (lattice (side k) y))) :=
  HD.lattice_lower k

/-! ## Disjoint clouds with position-dependent offsets -/

theorem sprinkle_distinct (L tag : Nat) (w : List Nat) :
    (sprinkle L tag w).Nodup :=
  HD.sprinkle_distinct L tag w

theorem sprinkle_disjoint (L : Nat) (w v : List Nat) :
    ∀ p ∈ sprinkle L 0 w, p ∉ sprinkle L 1 v :=
  HD.sprinkle_disjoint L w v

theorem sprinkle_ok (k tag : Nat) (ht : tag ≤ 1) {w : List Nat} (hw : w ∈ space k) :
    Decorates (side k) (size k + 2) w (sprinkle (side k) tag w) :=
  HD.sprinkle_ok k tag ht hw

theorem distinct_lower (k : Nat) (A B : List Nat → List Nat → List Point)
    (orders : ∀ x ∈ space k, ∀ y ∈ space k,
      (A x y).Perm (sprinkle (side k) 0 x) ∧ (B x y).Perm (sprinkle (side k) 1 y)) :
    (size k) ^ 2 * (cells k ^ size k) ^ 2 ≤ 3200 * load k *
      tot (space k) (fun x => tot (space k)
        (fun y => squareCost (side k) (size k + 2) (A x y) (B x y))) :=
  HD.distinct_lower k A B orders

end HD.Results
