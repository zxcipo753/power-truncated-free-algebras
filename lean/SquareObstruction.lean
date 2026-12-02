import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace SquareObstruction

variable (K : Type*) [Field K]

private def A : Matrix (Fin 4) (Fin 4) K := fun i j =>
  match i.val, j.val with
  | 0, 2 | 1, 3 | 2, 1 => 1
  | _, _ => 0

private def B : Matrix (Fin 4) (Fin 4) K := fun i j =>
  match i.val, j.val with
  | 0, 2 | 1, 3 | 2, 1 | 3, 1 => -1
  | 2, 0 | 3, 0 => 1
  | _, _ => 0

private def A2 : Matrix (Fin 4) (Fin 4) K := fun i j =>
  match i.val, j.val with
  | 0, 1 | 2, 3 => 1
  | _, _ => 0

private def B2 : Matrix (Fin 4) (Fin 4) K := fun i j =>
  match i.val, j.val with
  | 0, 0 | 1, 0 | 2, 2 | 3, 2 => -1
  | 0, 1 | 1, 1 | 2, 3 | 3, 3 => 1
  | _, _ => 0

private def P : Matrix (Fin 4) (Fin 4) K := fun i j =>
  match i.val, j.val with
  | 0, 0 | 2, 2 => -1
  | 0, 1 | 2, 3 => 1
  | _, _ => 0

private theorem pow_A : A K ^ 2 = A2 K := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pow_two, A, A2, Matrix.mul_apply, Fin.sum_univ_four]

private theorem pow_B : B K ^ 2 = B2 K := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pow_two, B, B2, Matrix.mul_apply, Fin.sum_univ_four]

private theorem fourth_A : A K ^ 4 = 0 := by
  change (A K ^ (2 * 2)) = 0
  rw [pow_mul, pow_A]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pow_two, A2, Matrix.mul_apply, Fin.sum_univ_four]

private theorem fourth_B : B K ^ 4 = 0 := by
  change (B K ^ (2 * 2)) = 0
  rw [pow_mul, pow_B]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pow_two, B2, Matrix.mul_apply, Fin.sum_univ_four]

private theorem add_square_zero : (A K + B K) ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, A, B, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply]

private theorem pair_product : A K ^ 2 * B K ^ 2 = P K := by
  rw [pow_A, pow_B]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A2, B2, P, Matrix.mul_apply, Fin.sum_univ_four]

private theorem power_nonzero (m : ℕ) : P K ^ m ≠ 0 := by
  have hh (n : ℕ) : (P K ^ n) 0 0 = (-1 : K) ^ n := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
      simp [P, hn]
  intro h
  have hh' := hh m
  rw [h, Matrix.zero_apply] at hh'
  exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hh'.symm

def x : FreeAlgebra K Bool := FreeAlgebra.ι K false
def y : FreeAlgebra K Bool := FreeAlgebra.ι K true

def relations : Set (FreeAlgebra K Bool) := {x K ^ 4, y K ^ 4, (x K + y K)^2}

/-- Arbitrarily long words survive after imposing fourth powers and the square
of a nontrivial linear combination of the generators. -/
theorem square_relation_not_admissible (m : ℕ) :
    (x K ^ 2 * y K ^ 2) ^ m ∉ TwoSidedIdeal.span (relations K) := by
  let φ := FreeAlgebra.lift K (fun b : Bool => if b then B K else A K)
  have hx : φ (x K) = A K := by simp [φ, x, FreeAlgebra.lift_ι_apply]
  have hy : φ (y K) = B K := by simp [φ, y, FreeAlgebra.lift_ι_apply]
  have H : TwoSidedIdeal.span (relations K) ≤ TwoSidedIdeal.ker φ.toRingHom := by
    apply TwoSidedIdeal.span_le.mpr
    intro z hz
    apply (TwoSidedIdeal.mem_ker φ.toRingHom).mpr
    change φ z = 0
    simp only [relations, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h | h
    · rw [h, map_pow, hx, fourth_A]
    · rw [h, map_pow, hy, fourth_B]
    · rw [h, map_pow, map_add, hx, hy, add_square_zero]
  intro h
  have hh := (TwoSidedIdeal.mem_ker φ.toRingHom).mp (H h)
  change φ ((x K ^ 2 * y K ^ 2) ^ m) = 0 at hh
  rw [map_pow, map_mul, map_pow, map_pow, hx, hy, pair_product] at hh
  exact power_nonzero K m hh

#print axioms square_relation_not_admissible
end SquareObstruction
