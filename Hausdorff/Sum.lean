import Std

/-! Elementary finite sums with multiplicities. All averages are cross-multiplied. -/
namespace HD

def tot {α : Type} (l : List α) (f : α → Nat) := (l.map f).sum

variable {α β : Type}
@[simp] theorem tn (f : α → Nat) : tot [] f = 0 := rfl
@[simp] theorem tc (x : α) (xs : List α) (f : α → Nat) :
    tot (x::xs) f = f x + tot xs f := rfl

theorem tconst (l : List α) (c : Nat) : tot l (fun _ => c) = l.length * c := by
  induction l <;> simp_all [Nat.add_mul, Nat.add_comm]

theorem tadd (l : List α) (f g : α → Nat) :
    tot l (fun x => f x + g x) = tot l f + tot l g := by
  induction l <;> simp_all <;> omega

theorem tmul (l : List α) (c : Nat) (f : α → Nat) :
    tot l (fun x => c * f x) = c * tot l f := by
  induction l <;> simp_all [Nat.mul_add]

theorem tmono {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    tot l f ≤ tot l g := by
  induction l with
  | nil => simp
  | cons x l ih =>
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem teq {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    tot l f = tot l g := by
  exact Nat.le_antisymm (tmono fun x hx => Nat.le_of_eq (h x hx)) (tmono fun x hx => Nat.le_of_eq (h x hx).symm)

theorem tone {l : List α} {x : α} (hx : x ∈ l) (f : α → Nat) : f x ≤ tot l f := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem tperm {l l' : List α} (hp : l.Perm l') (f : α → Nat) : tot l f = tot l' f := by
  induction hp with
  | nil => rfl
  | cons x p ih => simp [ih]
  | swap => simp only [tc]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem tmap (l : List α) (g : α → β) (f : β → Nat) :
    tot (l.map g) f = tot l (fun x => f (g x)) := by
  simp [tot, Function.comp_def]

theorem tapp (l l' : List α) (f : α → Nat) :
    tot (l ++ l') f = tot l f + tot l' f := by
  induction l <;> simp_all [Nat.add_assoc]

theorem tflat (l : List α) (g : α → List β) (f : β → Nat) :
    tot (l.flatMap g) f = tot l (fun x => tot (g x) f) := by
  induction l <;> simp_all [tapp]

theorem tswap (l : List α) (s : List β) (f : α → β → Nat) :
    tot l (fun x => tot s (f x)) = tot s (fun y => tot l (fun x => f x y)) := by
  induction l <;> simp_all [tadd, tconst]

theorem tcount (l : List Nat) (a : Nat) :
    tot l (fun x => if x = a then 1 else 0) = l.count a := by
  induction l <;> simp_all [List.count_cons, Nat.add_comm]

theorem count_range {a q : Nat} (h : a < q) : (List.range q).count a = 1 := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [List.range_succ, List.count_append]
    by_cases e : a = q
    · subst a
      rw [List.count_eq_zero.mpr (by simp)]
      simp
    · simp [ih (by omega), Ne.symm e]

theorem countTotal {l : List Nat} {q : Nat} (hl : ∀ x ∈ l, x < q) :
    tot (List.range q) (fun a => l.count a) = l.length := by
  induction l with
  | nil => simp [tconst]
  | cons x l ih =>
    have hx := hl x (by simp)
    simp only [List.count_cons, beq_iff_eq, tadd, ih (fun y hy => hl y (by simp [hy]))]
    rw [show (fun a => if x = a then 1 else 0 : Nat → Nat) =
        (fun a => if a = x then 1 else 0) by funext a; simp [eq_comm]]
    rw [tcount, count_range hx, List.length_cons]
end HD
