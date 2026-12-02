import TruncatedArithmetic
import ShortWords
import FilteredPresentation

/-! Glue between the concrete free algebra and the finite-dimensional growth
argument. Kernel control for the relator map is the remaining input. -/
namespace WordDerivative

noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

/-- The augmented last-letter map with its target cutoff as its index.
The zero-index version is unused by the positive-cutoff presentation. -/
def muAt (I : TwoSidedIdeal (F K (Fin r))) (m : ℕ) :
    K × (Fin r → Trunc I (m-1)) →ₗ[K] Trunc I m :=
  match m with
  | 0 => 0
  | m+1 => mu I m

theorem muAt_surj (I : TwoSidedIdeal (F K (Fin r))) (m : ℕ) (hm : 0 < m) :
    Function.Surjective (muAt I m) := by
  cases m with
  | zero => omega
  | succ m => exact mu_surj I m

instance finite_trunc (I : TwoSidedIdeal (F K (Fin r))) (m : ℕ) :
    FiniteDimensional K (Trunc I m) :=
  finite_truncated_quotient m (cutoff I m) le_sup_right

theorem finrank_trunc_zero (I : TwoSidedIdeal (F K (Fin r))) :
    Module.finrank K (Trunc I 0) = 0 := by
  change Module.finrank K ((F K (Fin r)) ⧸ cutoff I 0) = 0
  rw [cutoff_zero]
  exact Module.finrank_zero_of_subsingleton

/-- Once every last-letter dependency is covered by the relator columns,
the full quotient is infinite-dimensional if the presentation polynomial
is nonpositive at an interior point of the geometric interval. -/
theorem infinite_of_truncated_relators
    (I : TwoSidedIdeal (F K (Fin r))) (d n : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hpoly : 1-(r:ℝ)*t+t^d+(r:ℝ)*t^n ≤ 0)
    (ρ : ∀ m, (Trunc I (m-d) × (Fin r → Trunc I (m-n))) →ₗ[K]
      (K × (Fin r → Trunc I (m-1))))
    (hρ : ∀ m, 0 < m → LinearMap.ker (muAt I m) ≤ LinearMap.range (ρ m)) :
    ¬ FiniteDimensional K ((F K (Fin r)) ⧸ idealSub I) := by
  intro hfinite
  letI := hfinite
  apply MagicPolynomials.FilteredPresentation.unbounded_over_truncation
    (Trunc I) (finrank_trunc_zero I) r d n t ht0 ht1 hpoly (muAt I) ρ (muAt_surj I) hρ
  exact ⟨_, fun m => quotient_finrank_anti (show idealSub I ≤ cutoff I m from le_sup_left)⟩

#print axioms infinite_of_truncated_relators
end
end WordDerivative
