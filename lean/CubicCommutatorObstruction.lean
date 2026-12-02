import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace CubicCommutatorObstruction

variable (K : Type*) [Field K]
local notation "Mat" => Matrix (Fin 3) (Fin 3) K

private def A : Mat := fun i j =>
  match i.val,j.val with
  | 0,1 | 1,2 => 1
  | _,_ => 0

private def B : Mat := fun i j =>
  match i.val,j.val with
  | 0,0 | 0,2 | 1,0 => -2
  | 0,1 => 2
  | 1,1 | 2,0 | 2,2 => 1
  | 1,2 => -3
  | 2,1 => -1
  | _,_ => 0

private def P : Mat := fun i j =>
  match i.val,j.val with
  | 0,0 => -2
  | 0,1 | 1,0 | 1,2 => 1
  | 0,2 => -3
  | 1,1 => -1
  | _,_ => 0

private def Q : Mat := fun i j =>
  match i.val,j.val with
  | 0,0 | 0,1 | 1,0 => -1
  | 1,1 => -2
  | _,_ => 0

private theorem cube_A : A K ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, A, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]

private theorem cube_B : B K ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, B, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]

private theorem pair : A K * B K = P K := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, B, P, Matrix.mul_apply, Fin.sum_univ_three]

private theorem recovery : Q K * P K * P K = P K := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three]

set_option maxHeartbeats 1000000 in
private theorem cubic : A K * B K - B K * A K +
    (A K ^ 2 * B K - A K * B K ^ 2 - B K * A K ^ 2 + B K ^ 2 * A K) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, B, pow_two, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_three]

private theorem surviving (m : ℕ) : P K ^ (m+1) ≠ 0 := by
  induction m with
  | zero =>
    simp only [zero_add, pow_one]
    intro h
    have h' := congrArg (fun M : Mat => M 0 1) h
    have hh : (1 : K) = 0 := h'
    exact one_ne_zero hh
  | succ m ih =>
    intro h
    apply ih
    have h' : Q K * P K ^ (m+1+1) = 0 := by rw [h,mul_zero]
    rw [show m+1+1=2+m by omega, pow_add, pow_two] at h'
    simp only [← mul_assoc, recovery] at h'
    simpa only [pow_succ'] using h'

def x : FreeAlgebra K Bool := FreeAlgebra.ι K false
def y : FreeAlgebra K Bool := FreeAlgebra.ι K true

def polynomial : FreeAlgebra K Bool :=
  x K * y K - y K * x K +
    (x K ^ 2 * y K - x K * y K ^ 2 - y K * x K ^ 2 + y K ^ 2 * x K)

def relations : Set (FreeAlgebra K Bool) := {x K ^ 3, y K ^ 3, polynomial K}

/-- A ±1 cubic perturbation of the commutator leaves arbitrarily long words,
despite its magic homogeneous quadratic part. This holds over every field. -/
theorem surviving_alternating_words (m : ℕ) :
    (x K * y K)^(m+1) ∉ TwoSidedIdeal.span (relations K) := by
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
    · rw [h, map_pow, hx, cube_A]
    · rw [h, map_pow, hy, cube_B]
    · simp only [h, polynomial, map_add, map_sub, map_mul, map_pow, hx, hy, cubic]
  intro h
  have hh := (TwoSidedIdeal.mem_ker φ.toRingHom).mp (H h)
  change φ ((x K * y K)^(m+1)) = 0 at hh
  rw [map_pow, map_mul, hx, hy, pair] at hh
  exact surviving K m hh

#print axioms surviving_alternating_words
end CubicCommutatorObstruction
