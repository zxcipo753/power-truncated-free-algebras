import FilteredGrowth
import FilteredRank

/-! Rank and growth for a family of truncated quotient presentations.
The stage indexed by `m` retains words of degree strictly smaller than `m`. -/
namespace MagicPolynomials.FilteredPresentation

open FilteredGrowth FilteredRank

variable {K : Type*} [Field K] (A : ℕ → Type*)
  [∀ m, AddCommGroup (A m)] [∀ m, Module K (A m)] [∀ m, FiniteDimensional K (A m)]

omit [∀ m, FiniteDimensional K (A m)] in
private theorem delay_dimension (hzero : Module.finrank K (A 0) = 0) (k i : ℕ) :
    delay k (fun i => (Module.finrank K (A (i+1)) : ℝ)) i =
      (Module.finrank K (A (i+1-k)) : ℝ) := by
  by_cases hi : k ≤ i
  · rw [delay, if_pos hi, show i+1-k=i-k+1 by omega]
  · rw [delay, if_neg hi, show i+1-k=0 by omega, hzero, Nat.cast_zero]

/-- The finite-dimensional presentation ranks imply unbounded dimension of
the truncated quotients whenever the presentation polynomial is nonpositive. -/
theorem unbounded_over_truncation (hzero : Module.finrank K (A 0) = 0)
    (r d n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hpoly : 1 - (r : ℝ)*t + t^d + (r : ℝ)*t^n ≤ 0)
    (μ : ∀ m, (K × (Fin r → A (m-1))) →ₗ[K] A m)
    (ρ : ∀ m, (A (m-d) × (Fin r → A (m-n))) →ₗ[K] (K × (Fin r → A (m-1))))
    (hμ : ∀ m, 0 < m → Function.Surjective (μ m))
    (hρ : ∀ m, 0 < m → LinearMap.ker (μ m) ≤ LinearMap.range (ρ m)) :
    ¬ ∃ B : ℕ, ∀ m, Module.finrank K (A m) ≤ B := by
  let H := fun i => (Module.finrank K (A (i+1)) : ℝ)
  intro hb
  refine unbounded_of_recurrence H r d n ht0 ht1 (fun i => by dsimp [H]; positivity) ?_ hpoly ?_
  · intro i
    simp only [H, delay_dimension A hzero]
    have h := presentation_rank r (μ (i+1)) (ρ (i+1)) (hμ (i+1) (Nat.succ_pos i)) (hρ (i+1) (Nat.succ_pos i))
    have hr : (1 : ℝ) + (r : ℝ) * (Module.finrank K (A (i+1-1)) : ℝ) ≤
        (Module.finrank K (A (i+1)) : ℝ) +
          (Module.finrank K (A (i+1-d)) : ℝ) +
          (r : ℝ) * (Module.finrank K (A (i+1-n)) : ℝ) := by
      exact_mod_cast h
    linarith only [hr]
  · obtain ⟨B,hB⟩ := hb
    refine ⟨(B : ℝ), fun i => ?_⟩
    dsimp [H]
    exact_mod_cast hB (i+1)

#print axioms unbounded_over_truncation
end MagicPolynomials.FilteredPresentation
