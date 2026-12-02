import HigherVariableStatement
import TruncatedGrowth
import TruncatedRelators

/-! Conversion of the exact higher-variable question to the monoid
algebra presentation used in the growth argument. -/
namespace MagicPolynomials

open WordDerivative
noncomputable section

variable (K : Type*) [Field K] {r : ℕ}

local notation "e" => (FreeAlgebra.equivMonoidAlgebraFreeMonoid :
  FreeAlgebra K (Fin r) ≃ₐ[K] F K (Fin r))

@[simp] theorem equiv_generator (i : Fin r) :
    e (FreeAlgebra.ι K i) = letter i := by
  unfold FreeAlgebra.equivMonoidAlgebraFreeMonoid
  rw [AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

@[simp] theorem equiv_word (w : List (Fin r)) :
    e (word K r w) = Finsupp.single (FreeMonoid.ofList w) 1 := by
  induction w with
  | nil =>
      simpa only [word, List.map_nil, List.prod_nil, map_one, FreeMonoid.ofList_nil]
        using (MonoidAlgebra.one_def : (1 : F K (Fin r)) = MonoidAlgebra.single 1 1)
  | cons i w ih =>
      change e (FreeAlgebra.ι K i * word K r w) = _
      rw [map_mul, equiv_generator, ih, FreeMonoid.ofList_cons]
      change MonoidAlgebra.single (FreeMonoid.of i) 1 *
        MonoidAlgebra.single (FreeMonoid.ofList w) 1 = MonoidAlgebra.single _ 1
      rw [MonoidAlgebra.single_mul_single,mul_one]

theorem equiv_relation_membership {f p : FreeAlgebra K (Fin r)} (n : ℕ)
    (hp : p ∈ TwoSidedIdeal.span (powerRelations K r n f)) :
    e p ∈ relationIdeal (e f) n := by
  let J := relationIdeal (e f) n
  have hsub : (TwoSidedIdeal.span (powerRelations K r n f)) ≤ J.comap (e).toRingHom := by
    apply TwoSidedIdeal.span_le.mpr
    intro q hq
    apply (TwoSidedIdeal.mem_comap (e).toRingHom).mpr
    apply TwoSidedIdeal.subset_span
    rcases hq with he | ⟨i,hi⟩
    · subst q
      exact Set.mem_insert _ _
    · subst q
      apply Set.mem_insert_of_mem
      refine ⟨i, ?_⟩
      change letter i ^ n = e ((FreeAlgebra.ι K i)^n)
      rw [map_pow, equiv_generator]
  exact (TwoSidedIdeal.mem_comap (e).toRingHom).mp (hsub hp)

theorem finite_if_words_vanish (f : FreeAlgebra K (Fin r)) (b n : ℕ)
    (hb : ∀ w : List (Fin r), b ≤ w.length →
      word K r w ∈ TwoSidedIdeal.span (powerRelations K r n f)) :
    FiniteDimensional K
      ((F K (Fin r)) ⧸ idealSub (relationIdeal (e f) n)) := by
  apply finite_truncated_quotient b _ (filtration_le_of_long_words b _ ?_)
  intro w hw
  have h := equiv_relation_membership K n (hb w.toList hw)
  rw [equiv_word, FreeMonoid.ofList_toList] at h
  exact h

/-- The word-basis formulation of having no terms in degree below two. -/
theorem order_of_noLinearOrConstant {f : FreeAlgebra K (Fin r)}
    (hf : noLinearOrConstantTerms K r f) : e f ∈ filtration 2 := by
  apply mem_filtration.mpr
  intro w hw
  by_contra hn
  exact not_le.mpr hw (hf w hn)

/-- A single relation of order at least two cannot yield finite-dimensional
quotients in three or more generators when the power cutoff is at least four. -/
theorem threeOrMore_infinite (hr : 3 ≤ r) (q : F K (Fin r)) (hq : q ∈ filtration 2)
    (n : ℕ) (hn : 4 ≤ n) :
    ¬ FiniteDimensional K ((F K (Fin r)) ⧸ idealSub (relationIdeal q n)) := by
  let I := relationIdeal q n
  let column : ∀ m : ℕ, (Trunc I (m-2) × (Fin r → Trunc I (m-n))) →ₗ[K]
      (K × (Fin r → Trunc I (m-1))) := fun m =>
    match m with
    | 0 => 0
    | m+1 => rho q n 2 m (by omega) (by decide) hq
  have hcover (m : ℕ) (hm : 0 < m) :
      LinearMap.ker (muAt I m) ≤ LinearMap.range (column m) := by
    cases m with
    | zero => omega
    | succ m => exact rho_covers q n 2 m (by omega) (by decide) hq
  apply infinite_of_truncated_relators I 2 n (1/2) (by norm_num) (by norm_num) _ column hcover
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hpow : (1/2 : ℝ)^n ≤ (1/2 : ℝ)^4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hmul := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) r)
  norm_num at hmul ⊢
  linarith only [hr',hmul]

/-- The explicit higher-variable question has a negative answer. -/
theorem no_higherVariableExists : ¬ higherVariableExists K := by
  rintro ⟨s, hs, f, hf, hlong⟩
  obtain ⟨b, _, hb⟩ := hlong 4 (by decide)
  exact threeOrMore_infinite K hs (FreeAlgebra.equivMonoidAlgebraFreeMonoid f)
    (order_of_noLinearOrConstant K hf) 4 (by decide)
    (finite_if_words_vanish K f b 4 hb)

#print axioms threeOrMore_infinite
#print axioms no_higherVariableExists

end
end MagicPolynomials
