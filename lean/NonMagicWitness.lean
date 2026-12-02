import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

namespace MagicPolynomials
open Matrix

def x (K : Type*) [Semiring K] : Matrix (Fin 2) (Fin 2) K := fun i j =>
  if i = 0 ∧ j = 1 then 1 else 0

def y (K : Type*) [Semiring K] : Matrix (Fin 2) (Fin 2) K := fun i j =>
  if i = 1 ∧ j = 0 then 1 else 0

def e (K : Type*) [Semiring K] : Matrix (Fin 2) (Fin 2) K := fun i j =>
  if i = 0 ∧ j = 0 then 1 else 0

variable (K : Type*) [Semiring K]

theorem square_x : x K * x K = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [x, Matrix.mul_apply, Fin.sum_univ_two]

theorem square_y : y K * y K = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [y, Matrix.mul_apply, Fin.sum_univ_two]

theorem xy : x K * y K = e K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [x, y, e, Matrix.mul_apply, Fin.sum_univ_two]

theorem idem : e K * e K = e K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply, Fin.sum_univ_two]

theorem alternating_nonzero [Nontrivial K] (n : ℕ) :
    (x K * y K) ^ (n+1) ≠ 0 := by
  rw [xy]
  have hp : ∀ m : ℕ, e K ^ (m+1) = e K := by
    intro m
    induction m with
    | zero => simp
    | succ m hm => rw [pow_succ, hm, idem]
  rw [hp]
  intro hz
  have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) K => m 0 0) hz
  simp [e] at h

theorem example_vanishes :
    x K * (y K)^2 + (y K)^2 + (y K)^2 * x K = 0 := by
  simp [pow_two, square_y]

section Free
variable (R : Type*) [CommRing R] [Nontrivial R]

def X : FreeAlgebra R Bool := FreeAlgebra.ι R false
def Y : FreeAlgebra R Bool := FreeAlgebra.ι R true

def offendingRelations (n : ℕ) : Set (FreeAlgebra R Bool) :=
  {X R ^ n, Y R ^ n, X R * (Y R)^2 + (Y R)^2 + (Y R)^2 * X R}

/-- In the original two-sided ideal, arbitrarily long alternating words survive. -/
theorem not_mem_relations (n : ℕ) (hn : 2 ≤ n) (m : ℕ) :
    (X R * Y R)^(m+1) ∉ TwoSidedIdeal.span (offendingRelations R n) := by
  let φ := FreeAlgebra.lift R (fun b : Bool => if b then y R else x R)
  have hx : φ (X R) = x R := by simp [φ, X, FreeAlgebra.lift_ι_apply]
  have hy : φ (Y R) = y R := by simp [φ, Y, FreeAlgebra.lift_ι_apply]
  have hzero {z : Matrix (Fin 2) (Fin 2) R} (hz : z*z=0) : z^n=0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_two, hz, zero_mul]
  have H : TwoSidedIdeal.span (offendingRelations R n) ≤ TwoSidedIdeal.ker φ.toRingHom := by
    apply TwoSidedIdeal.span_le.mpr
    intro z hz
    apply (TwoSidedIdeal.mem_ker φ.toRingHom).mpr
    change φ z = 0
    simp only [offendingRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h | h
    · rw [h, map_pow, hx]; exact hzero (square_x R)
    · rw [h, map_pow, hy]; exact hzero (square_y R)
    · rw [h, map_add, map_add, map_mul, map_mul, map_pow, hx, hy]
      exact example_vanishes R
  intro hm
  have hh : (X R * Y R)^(m+1) ∈ TwoSidedIdeal.ker φ.toRingHom := H hm
  have h := (TwoSidedIdeal.mem_ker φ.toRingHom).mp hh
  change φ ((X R * Y R)^(m+1)) = 0 at h
  rw [map_pow, map_mul, hx, hy] at h
  exact alternating_nonzero R m h

end Free
#print axioms not_mem_relations
#print axioms alternating_nonzero
#print axioms example_vanishes
end MagicPolynomials
