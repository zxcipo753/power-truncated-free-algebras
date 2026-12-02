import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.NoncommRing

open scoped BigOperators Matrix
namespace CubicPositiveCharacteristic
variable (K : Type*) [Field K]

private def upper (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  fun i j => if i < j then 1 else 0

private theorem pow_upper_zero (d k : ℕ) (i j : Fin d) (h : j.val < i.val+k) :
    (upper K d ^ k) i j = 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    intro e
    subst j
    omega
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l < j
    · have hl' : l.val < j.val := hl
      rw [ih l (by omega), zero_mul]
    · simp [upper,hl]

private theorem nilpotent_upper (d : ℕ) : upper K d ^ d = 0 := by
  ext i j
  exact pow_upper_zero K d d i j (by omega)

private def ones (d : ℕ) : Matrix (Fin d) (Fin d) K := fun _ _ => 1

private theorem upper_add_lower (d : ℕ) :
    upper K d + (upper K d)ᵀ = ones K d - 1 := by
  ext i j
  simp only [upper, ones, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt_of_ge h.le, Matrix.one_apply_ne (ne_of_lt h)]
  · simp
  · simp [h, not_lt_of_ge h.le, Matrix.one_apply_ne (ne_of_gt h)]

private theorem ones_idem (p : ℕ) (hcast : (p : K) = 0) :
    ones K (p+1) * ones K (p+1) = ones K (p+1) := by
  ext i j
  simp [ones, Matrix.mul_apply, hcast]

private theorem relation (p : ℕ) (hcast : (p : K) = 0) :
    let X := upper K (p+1)
    let Y := Xᵀ
    X*(X+Y) + X*(X+Y)^2 = 0 := by
  dsimp only
  rw [upper_add_lower, pow_two]
  have h := ones_idem K p hcast
  calc
    _ = upper K (p+1) * ((ones K (p+1) * ones K (p+1)) - ones K (p+1)) := by noncomm_ring
    _ = 0 := by rw [h, sub_self, mul_zero]

private def trunc (p : ℕ) (A : Matrix (Fin (p+1)) (Fin (p+1)) K) : Matrix (Fin p) (Fin p) K :=
  A.submatrix Fin.castSucc Fin.castSucc

private def V (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if i ≤ j then 1 else 0

private theorem trunc_mul (p : ℕ) :
    trunc K p (upper K (p+1) * (upper K (p+1))ᵀ) = V K p * (V K p)ᵀ := by
  ext i j
  simp only [trunc, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fin.sum_univ_succ]
  simp [upper, V, Fin.castSucc_lt_succ_iff]

private theorem last_row (p : ℕ) (j : Fin (p+1)) :
    (upper K (p+1) * (upper K (p+1))ᵀ) (Fin.last p) j = 0 := by
  simp [Matrix.mul_apply, upper, not_lt_of_ge (Fin.le_last _)]

private theorem trunc_pow (p k : ℕ) :
    trunc K p ((upper K (p+1) * (upper K (p+1))ᵀ)^k) = (V K p * (V K p)ᵀ)^k := by
  let G := upper K (p+1) * (upper K (p+1))ᵀ
  change trunc K p (G^k) = (V K p * (V K p)ᵀ)^k
  induction k with
  | zero =>
    simp only [pow_zero, trunc]
    ext i j
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih, ← trunc_mul]
    ext i j
    simp only [trunc, Matrix.submatrix_apply, Matrix.mul_apply]
    rw [Fin.sum_univ_castSucc]
    rw [show G (Fin.last p) j.castSucc = 0 from last_row K p _, mul_zero, add_zero]
    rfl

private theorem det_V (p : ℕ) : (V K p).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · simp [V]
  · intro i j h
    exact if_neg (not_le_of_gt h)

private theorem pow_product_ne_zero (p k : ℕ) (hp : 0 < p) :
    (upper K (p+1) * (upper K (p+1))ᵀ)^k ≠ 0 := by
  letI : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  intro h
  have h' := trunc_pow K p k
  rw [h] at h'
  have hd := congrArg Matrix.det h'
  simp [trunc, Matrix.det_zero, Matrix.det_mul, Matrix.det_pow, det_V] at hd

def x : FreeAlgebra K Bool := FreeAlgebra.ι K false
def y : FreeAlgebra K Bool := FreeAlgebra.ι K true

def polynomial : FreeAlgebra K Bool :=
  x K * (x K + y K) + x K * (x K + y K)^2

def relations (p : ℕ) : Set (FreeAlgebra K Bool) := {x K ^ (p+1), y K ^ (p+1), polynomial K}

/-- In every positive characteristic a cubic perturbation of x(x+y)
has arbitrarily long surviving words in the uncompleted quotient. -/
theorem surviving_alternating_words (p m : ℕ) (hp : 0 < p) (hcast : (p : K) = 0) :
    (x K * y K)^m ∉ TwoSidedIdeal.span (relations K p) := by
  let X := upper K (p+1)
  let φ := FreeAlgebra.lift K (fun b : Bool => if b then Xᵀ else X)
  have hx : φ (x K) = X := by simp [φ, x, FreeAlgebra.lift_ι_apply]
  have hy : φ (y K) = Xᵀ := by simp [φ, y, FreeAlgebra.lift_ι_apply]
  have nx : X^(p+1) = 0 := nilpotent_upper K (p+1)
  have ny : (Xᵀ)^(p+1) = 0 := by rw [← Matrix.transpose_pow, nx]; simp
  have H : TwoSidedIdeal.span (relations K p) ≤ TwoSidedIdeal.ker φ.toRingHom := by
    apply TwoSidedIdeal.span_le.mpr
    intro z hz
    apply (TwoSidedIdeal.mem_ker φ.toRingHom).mpr
    change φ z = 0
    simp only [relations, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h | h
    · rw [h, map_pow, hx, nx]
    · rw [h, map_pow, hy, ny]
    · rw [h]
      simp only [polynomial, map_add, map_mul, map_pow, hx, hy]
      exact relation K p hcast
  intro h
  have hh := (TwoSidedIdeal.mem_ker φ.toRingHom).mp (H h)
  change φ ((x K * y K)^m) = 0 at hh
  rw [map_pow, map_mul, hx, hy] at hh
  exact pow_product_ne_zero K p m hp hh

#print axioms surviving_alternating_words
end CubicPositiveCharacteristic
