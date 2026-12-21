import Hausdorff.Square
namespace HD

/-- Each original sample position has a different horizontal subcell
    offset. The vertical offset records which input it belongs to. -/
def sprinkle (L tag : Nat) : List Nat → List Point
  | [] => []
  | x::xs => ⟨x%L, x/L, xs.length, tag⟩ :: sprinkle L tag xs

theorem sprinkle_tag {L tag : Nat} {w : List Nat} {p : Point}
    (h : p ∈ sprinkle L tag w) : p.dx < w.length ∧ p.dy = tag := by
  induction w with
  | nil => simp [sprinkle] at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e|he
    · subst p; simp
    have h' := ih he
    rw [List.length_cons]
    exact ⟨by omega, h'.2⟩

theorem sprinkle_distinct (L tag : Nat) (w : List Nat) :
    (sprinkle L tag w).Nodup := by
  induction w with
  | nil => simp [sprinkle]
  | cons x xs ih =>
    rw [sprinkle,List.nodup_cons]
    exact ⟨fun h => Nat.lt_irrefl _ (sprinkle_tag h).1,ih⟩

theorem sprinkle_disjoint (L : Nat) (w v : List Nat) :
    ∀ p ∈ sprinkle L 0 w, p ∉ sprinkle L 1 v := by
  intro p hp h
  exact Nat.zero_ne_one ((sprinkle_tag hp).2.symm.trans (sprinkle_tag h).2)

theorem sprinkle_labels (L tag : Nat) (w : List Nat) :
    (sprinkle L tag w).map (label L) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [sprinkle,List.map_cons,ih]
    simp [label,Nat.mod_add_div]

theorem sprinkle_valid {L R tag : Nat} {w : List Nat} (hL : 0 < L) (ht : tag < R)
    (len : w.length ≤ R) (hw : ∀ i ∈ w, i < L^2) :
    ∀ p ∈ sprinkle L tag w, valid L R p := by
  induction w with
  | nil => simp [sprinkle]
  | cons x xs ih =>
    intro p hp
    rw [List.length_cons] at len
    have e := hw x (by simp)
    rw [Nat.pow_two] at e
    rcases List.mem_cons.mp hp with rfl|he
    · exact ⟨Nat.mod_lt _ hL, (Nat.div_lt_iff_lt_mul hL).mpr e, len, ht⟩
    · exact ih (by omega) (fun z hz => hw z (by simp [hz])) p he

theorem sprinkle_ok (k tag : Nat) (ht : tag ≤ 1) {w : List Nat} (hw : w ∈ space k) :
    Decorates (side k) (size k+2) w (sprinkle (side k) tag w) := by
  obtain ⟨e,h⟩ := word_ok hw
  have hp : 0 < side k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  exact ⟨by rw [sprinkle_labels], sprinkle_valid hp (by omega) (by omega) h⟩

/-- Uniform and independent cell draws, spread to give two disjoint
    duplicate-free planar clouds. For EVERY adaptive ordering strategy. -/
theorem distinct_lower (k : Nat) (A B : List Nat → List Nat → List Point)
    (orders : ∀ x ∈ space k, ∀ y ∈ space k,
      (A x y).Perm (sprinkle (side k) 0 x) ∧ (B x y).Perm (sprinkle (side k) 1 y)) :
    (size k)^2 * (cells k ^ size k)^2 ≤ 3200 * load k *
      tot (space k) (fun x => tot (space k)
        (fun y => squareCost (side k) (size k+2) (A x y) (B x y))) := by
  apply square_lower
  intro x hx y hy
  obtain ⟨a,b⟩ := orders x hx y hy
  have u := sprinkle_ok k 0 (by decide) hx
  have v := sprinkle_ok k 1 (by decide) hy
  exact ⟨⟨(a.map _).trans u.1, fun p hp => u.2 p (a.mem_iff.mp hp)⟩,
         ⟨(b.map _).trans v.1, fun p hp => v.2 p (b.mem_iff.mp hp)⟩⟩
end HD
