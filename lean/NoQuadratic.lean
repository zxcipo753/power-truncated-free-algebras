import HigherVariableBridge

/-! In two generators, a quadratic term is necessary for the admissibility of
all power-truncated quotients. -/
namespace MagicPolynomials

open WordDerivative
noncomputable section
variable (K : Type*) [Field K]

/-- In two variables, a relator of order at least three fails to produce a
finite-dimensional quotient as soon as both power cutoffs are at least ten. -/
theorem two_no_quadratic_infinite (q : F K (Fin 2)) (hq : q ∈ filtration 3)
    (n : ℕ) (hn : 10 ≤ n) :
    ¬ FiniteDimensional K ((F K (Fin 2)) ⧸ idealSub (relationIdeal q n)) := by
  let I := relationIdeal q n
  let column : ∀ m : ℕ, (Trunc I (m-3) × (Fin 2 → Trunc I (m-n))) →ₗ[K]
      (K × (Fin 2 → Trunc I (m-1))) := fun m =>
    match m with
    | 0 => 0
    | m+1 => rho q n 3 m (by omega) (by decide) hq
  have hcover (m : ℕ) (hm : 0 < m) :
      LinearMap.ker (muAt I m) ≤ LinearMap.range (column m) := by
    cases m with
    | zero => omega
    | succ m => exact rho_covers q n 3 m (by omega) (by decide) hq
  apply infinite_of_truncated_relators I 3 n (2/3) (by norm_num) (by norm_num) _ column hcover
  have hp : (2/3 : ℝ)^n ≤ (2/3 : ℝ)^10 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  norm_num at hp ⊢
  linarith only [hp]

/-- Every two-variable magic relation with no constant or linear terms has
a nonzero coefficient at some quadratic word. -/
theorem exists_quadratic_of_magic (f : FreeAlgebra K (Fin 2))
    (hf : noLinearOrConstantTerms K 2 f)
    (hmagic : ∀ n : ℕ, 2 ≤ n → ∃ b : ℕ, ∀ w : List (Fin 2), b ≤ w.length →
      word K 2 w ∈ TwoSidedIdeal.span (powerRelations K 2 n f)) :
    ∃ w : FreeMonoid (Fin 2), w.length = 2 ∧
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid f) w ≠ 0 := by
  by_contra! hnot
  let q : F K (Fin 2) := FreeAlgebra.equivMonoidAlgebraFreeMonoid f
  have hq : q ∈ filtration 3 := by
    apply mem_filtration.mpr
    intro w hw
    by_cases h2 : w.length = 2
    · exact hnot w h2
    · by_contra hnonzero
      have hl := hf w hnonzero
      omega
  obtain ⟨b,hb⟩ := hmagic 10 (by decide)
  exact two_no_quadratic_infinite K q hq 10 (by decide) (finite_if_words_vanish K f b 10 hb)

#print axioms two_no_quadratic_infinite
#print axioms exists_quadratic_of_magic
end
end MagicPolynomials
