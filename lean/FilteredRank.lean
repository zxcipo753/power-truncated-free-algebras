import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! Finite-dimensional rank bounds for truncated presentation complexes.
The relator map is permitted to have a kernel. Its domain bounds the
dimension of all dependencies among the augmentation and letter columns. -/
namespace MagicPolynomials.FilteredRank

variable {K V W R Z : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup R] [Module K R] [FiniteDimensional K R]
  [AddCommGroup Z] [Module K Z]

omit [FiniteDimensional K W] in
/-- A surjective presentation map with kernel covered by the relator columns
gives the basic finite-dimensional inequality. -/
theorem rank_bound (μ : V →ₗ[K] W) (ρ : R →ₗ[K] V)
    (hμ : Function.Surjective μ) (hρ : LinearMap.ker μ ≤ LinearMap.range ρ) :
    Module.finrank K V ≤ Module.finrank K W + Module.finrank K R := by
  have h := μ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hμ, finrank_top] at h
  have hker := (Submodule.finrank_mono hρ).trans ρ.finrank_range_le
  omega

/-- Variant with the augmentation kept separate from the letter columns. -/
theorem augmented_rank_bound (μ : V →ₗ[K] W) (ρ : R →ₗ[K] V) (ε : W →ₗ[K] Z)
    (hε : Function.Surjective ε) (hexact : LinearMap.ker ε = LinearMap.range μ)
    (hρ : LinearMap.ker μ ≤ LinearMap.range ρ) :
    Module.finrank K V + Module.finrank K Z ≤ Module.finrank K W + Module.finrank K R := by
  have h₁ := μ.finrank_range_add_finrank_ker
  have h₂ := ε.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hε, finrank_top, hexact] at h₂
  have hker := (Submodule.finrank_mono hρ).trans ρ.finrank_range_le
  omega

variable {D L P : Type*}
  [AddCommGroup D] [Module K D] [FiniteDimensional K D]
  [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  [AddCommGroup P] [Module K P] [FiniteDimensional K P]

omit [FiniteDimensional K W] in
/-- The source consists of one scalar column and `r` letter columns.
The relations contribute one general-relator column and `r` power columns. -/
theorem presentation_rank (r : ℕ)
    (μ : (K × (Fin r → D)) →ₗ[K] W)
    (ρ : (L × (Fin r → P)) →ₗ[K] (K × (Fin r → D)))
    (hμ : Function.Surjective μ) (hρ : LinearMap.ker μ ≤ LinearMap.range ρ) :
    1 + r * Module.finrank K D ≤
      Module.finrank K W + Module.finrank K L + r * Module.finrank K P := by
  have h := rank_bound μ ρ hμ hρ
  simpa only [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, add_assoc] using h

/-- A scalar augmentation, supplied separately, also suffices. -/
theorem augmented_presentation_rank (r : ℕ)
    (μ : (Fin r → D) →ₗ[K] W) (ρ : (L × (Fin r → P)) →ₗ[K] (Fin r → D))
    (ε : W →ₗ[K] K) (hε : Function.Surjective ε)
    (hexact : LinearMap.ker ε = LinearMap.range μ)
    (hρ : LinearMap.ker μ ≤ LinearMap.range ρ) :
    1 + r * Module.finrank K D ≤
      Module.finrank K W + Module.finrank K L + r * Module.finrank K P := by
  have h := augmented_rank_bound μ ρ ε hε hexact hρ
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h
  rw [add_comm 1]
  simpa only [add_assoc] using h

#print axioms presentation_rank
#print axioms augmented_presentation_rank
end MagicPolynomials.FilteredRank
