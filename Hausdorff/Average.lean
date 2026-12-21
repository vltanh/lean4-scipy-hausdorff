import Hausdorff.Sampling
namespace HD

theorem twice (q : Nat) (hp : 0 < q) : 2*(q-1)^q ≤ q^q := by
  cases q with
  | zero => omega
  | succ a =>
    rw [Nat.succ_sub_one]
    by_cases hz : a = 0
    · simp [hz]
    have base (k : Nat) : a^k * (a+k) ≤ (a+1)^k * a := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h := Nat.mul_le_mul_right (a+1) ih
        rw [Nat.pow_succ,Nat.pow_succ]
        simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
          Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] at h ⊢
        omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
    apply Nat.le_trans _ (base (a+1))
    rw [Nat.two_mul,Nat.add_mul,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

theorem few_holes {q t : Nat} (hq : 0 < q) (ht : 4*q ≤ 2^t) :
    4 * tot (words q (q*t)) (holes q) ≤ q^(q*t) := by
  rw [missing_total,← Nat.mul_assoc,Nat.pow_mul,Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ ht)
    (by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (twice q hq) t)

theorem few_collisions {q t : Nat} (hq : 0 < q) (ht : 0 < t) :
    4 * tot (words q (q*t)) collisions ≤ (q*t)*(8*t)*q^(q*t) := by
  let n := q*t
  have hqn : q ≤ n := Nat.le_mul_of_pos_right _ ht
  have h := collision_total q n
  have k := Nat.mul_le_mul_right (q^n) (Nat.mul_le_mul_left n
    (show q+n ≤ n+n by omega))
  apply Nat.le_of_mul_le_mul_left _ hq
  change q*(4*tot (words q n) collisions) ≤ q*(n*(8*t)*q^n)
  calc
    _ = 4 * (q*tot (words q n) collisions) := by ac_rfl
    _ ≤ 4 * (n*(n+n)*q^n) := Nat.mul_le_mul_left 4 (by omega)
    _ = _ := by rw [← Nat.two_mul, show 8 = 4*2 by rfl]; unfold n; ac_rfl

/-- A cost is admissible when it is realized by an actual scan on arbitrary
    decorations of the two words. Both orders may be chosen after seeing
    both clouds. Even the distance matrix may depend on both words. -/
def Realizes (K : Nat) (x y : List Nat) (work : Nat) : Prop :=
  ∃ (α β : Type) (A : List α) (B : List β) (d : α → β → Nat)
    (cap r : Nat) (a : α → Nat) (b : β → Nat) (near : β → List Nat),
    (A.map a).Perm x ∧ (B.map b).Perm y ∧
    (∀ p ∈ A, ∀ z ∈ B, a p = b z → d p z ≤ r) ∧
    (∀ p ∈ A, ∀ z ∈ B, d p z < r → a p ∈ near z) ∧
    (∀ z ∈ B, (near z).length ≤ K) ∧
    work = (scan d cap B 0 A).2

theorem charge {q n j K u work : Nat} {x y : List Nat}
    (hx : x ∈ words q n) (hy : y ∈ words q n) (hj : j ≤ n)
    (hw : Realizes K x y work) :
    n*(j*u) ≤ u*work + j*collisions x + j*u*(j*K*u) + n*(j*u)*holes q y := by
  obtain ⟨α,β,A,B,d,cap,r,a,b,near,pa,pb,same,close,deg,rfl⟩ := hw
  obtain ⟨len,bnd⟩ := word_ok hx
  have ha : A.length = n := by simpa [len] using pa.length_eq
  have hb : B.length = n := by simpa [(word_ok hy).1] using pb.length_eq
  by_cases empty : holes q y = 0
  · have cov (p : α) (hp : p ∈ A) : ∃ z ∈ B, a p = b z := by
      have hq := bnd (a p) (pa.mem_iff.mp (List.mem_map.mpr ⟨p,hp,rfl⟩))
      have h := tone (List.mem_range.mpr hq) (absent y)
      have present : a p ∈ y := by
        unfold holes at empty
        by_cases hno : a p ∈ y
        · exact hno
        simp [absent,hno,empty] at h
      obtain ⟨z,hz,e⟩ := List.mem_map.mp (pb.mem_iff.mpr present)
      exact ⟨z,hz,e.symm⟩
    have h := grid_order A B d cap r j K u a b near (by omega) cov same close deg
    rw [ha,collision_perm pa] at h
    exact Nat.le_trans h (Nat.le_add_right ..)
  · exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero empty)) (Nat.le_add_left ..)
end HD

namespace HD
/-- Exact average lower bound for two independent uniform words. No
assumptions on the ordering algorithm or the in-cell data distribution. -/
theorem average_lower {q t j K : Nat}
    (hq : 0 < q) (ht : 0 < t) (big : 4*q ≤ 2^t)
    (fit : 32*(j*K) ≤ q) (hj : j ≤ q*t)
    (cost : List Nat → List Nat → Nat)
    (realized : ∀ x ∈ words q (q*t), ∀ y ∈ words q (q*t), Realizes K x y (cost x y)) :
    (q*t)*j*(q^(q*t))*(q^(q*t)) ≤
      4 * tot (words q (q*t)) (fun x => tot (words q (q*t)) (cost x)) := by
  let n := q*t
  let u := 8*t
  let M := q^n
  let W := words q n
  have size : W.length = M := word_size .. 
  have combine :
      tot W (fun _ => tot W (fun _ => n*(j*u))) ≤
      tot W (fun x => tot W (fun y =>
        u*cost x y + j*collisions x + j*u*(j*K*u) + n*(j*u)*holes q y)) :=
    tmono fun x hx => tmono fun y hy => charge hx hy hj (realized x hx y hy)
  simp only [tadd, tconst, tmul, size] at combine
  have e1 : 4 * tot W collisions ≤ n*u*M := few_collisions hq ht
  have e2 : 4 * tot W (holes q) ≤ M := few_holes hq big
  have e3 : 4*(j*K*u) ≤ n := by
    have h := Nat.mul_le_mul_right t fit
    rw [show 32 = 4*8 by rfl] at h
    unfold u n
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h
  have c1 : 4 * (M*(j*tot W collisions)) ≤ M*(M*(n*(j*u))) := by
    have h := Nat.mul_le_mul_left (M*j) e1
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have c2 : 4 * (M*(n*(j*u)*tot W (holes q))) ≤ M*(M*(n*(j*u))) := by
    have h := Nat.mul_le_mul_left (M*(n*(j*u))) e2
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have c3 : 4 * (M*(M*(j*u*(j*K*u)))) ≤ M*(M*(n*(j*u))) := by
    have h := Nat.mul_le_mul_left (M*(M*(j*u))) e3
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have main : M*(M*(n*(j*u))) ≤ 4 * (u*tot W (fun x => tot W (cost x))) := by omega
  apply Nat.le_of_mul_le_mul_left _ (show u > 0 from Nat.mul_pos (by decide) ht)
  change u*(n*j*M*M) ≤ u*(4*tot W (fun x => tot W (cost x)))
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using main

end HD
