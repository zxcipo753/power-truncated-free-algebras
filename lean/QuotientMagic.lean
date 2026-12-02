import MagicSpan
import Mathlib.RingTheory.TwoSidedIdeal.Operations

namespace MagicPolynomials

variable (K : Type*) [Field K]

private abbrev X : FreeAlgebra K Bool := FreeAlgebra.ι K false
private abbrev Y : FreeAlgebra K Bool := FreeAlgebra.ι K true

def definingIdeal (a b : K) (n : ℕ) : TwoSidedIdeal (FreeAlgebra K Bool) :=
  TwoSidedIdeal.span {X K ^ n, Y K ^ n, X K * Y K - (a • Y K ^ 2 + b • (Y K ^ 2 * X K))}

abbrev Presentation (a b : K) (n : ℕ) := (definingIdeal K a b n).ringCon.Quotient

instance (a b : K) (n : ℕ) : Algebra K (Presentation K a b n) :=
  let q := (definingIdeal K a b n).ringCon.mk'
  (q.comp (algebraMap K (FreeAlgebra K Bool))).toAlgebra' fun c u => by
    obtain ⟨v, rfl⟩ := Quotient.mk''_surjective u
    change q (algebraMap K (FreeAlgebra K Bool) c) * q v =
      q v * q (algebraMap K (FreeAlgebra K Bool) c)
    rw [← map_mul, ← map_mul, Algebra.commutes]

private def quotientMap (a b : K) (n : ℕ) : FreeAlgebra K Bool →ₐ[K] Presentation K a b n where
  __ := (definingIdeal K a b n).ringCon.mk'
  commutes' _ := rfl

private theorem quotient_zero (a b : K) (n : ℕ) (f : FreeAlgebra K Bool) :
    quotientMap K a b n f = 0 ↔ f ∈ definingIdeal K a b n := by
  let I := definingIdeal K a b n
  change ((f : I.ringCon.Quotient) = (↑(0 : FreeAlgebra K Bool) : I.ringCon.Quotient)) ↔ f ∈ I
  rw [RingCon.eq, I.rel_iff, sub_zero]

/-- The two-generator family is finite dimensional, and the long words vanish
in the actual presentation ideal for every common exponent. -/
theorem magic_quotient (a b : K) (n : ℕ) :
    Module.Finite K (Presentation K a b n) ∧
    ∀ w : List Bool, 2*n-1 ≤ w.length → evaluate (X K) (Y K) w ∈ definingIdeal K a b n := by
  let q := quotientMap K a b n
  let x := q (X K)
  let y := q (Y K)
  have hx : x^n = 0 := by
    rw [← map_pow]
    exact (quotient_zero K a b n _).mpr (TwoSidedIdeal.subset_span (by simp [definingIdeal]))
  have hy : y^n = 0 := by
    rw [← map_pow]
    exact (quotient_zero K a b n _).mpr (TwoSidedIdeal.subset_span (by simp [definingIdeal]))
  have hxy : x*y = a • y^2 + b • (y^2*x) := by
    have h := (quotient_zero K a b n _).mpr
      (TwoSidedIdeal.subset_span (by
        simp [definingIdeal] : X K * Y K - (a • Y K ^ 2 + b • (Y K ^ 2 * X K)) ∈
          {X K ^ n, Y K ^ n, X K * Y K - (a • Y K ^ 2 + b • (Y K ^ 2 * X K))}))
    change q (X K * Y K - (a • Y K ^ 2 + b • (Y K ^ 2 * X K))) = 0 at h
    simpa only [map_sub, map_mul, map_add, map_pow, map_smul, sub_eq_zero, x, y] using h
  have hgen : FreeAlgebra.lift K (fun z : Bool => if z then y else x) = q := by
    apply FreeAlgebra.hom_ext
    funext z
    cases z <;> simp [Function.comp_apply, FreeAlgebra.lift_ι_apply, x, y]
  have hsur : Function.Surjective q := Quotient.mk''_surjective
  refine ⟨finite_dimensional x y a b hxy hx hy (hgen.symm ▸ hsur), ?_⟩
  intro w hw
  have hmap : q (evaluate (X K) (Y K) w) = evaluate x y w := by
    clear hw
    induction w with
    | nil => simp [evaluate]
    | cons z w ih =>
        change q ((if z then Y K else X K) * evaluate (X K) (Y K) w) =
          (if z then y else x) * evaluate x y w
        rw [map_mul, ih]
        cases z <;> rfl
  apply (quotient_zero K a b n _).mp
  rw [hmap]
  exact long_word x y a b hxy hx hy w (by omega)

#print axioms magic_quotient
end MagicPolynomials
