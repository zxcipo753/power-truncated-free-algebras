import QuotientMagic
import MagicIndependence
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace MagicPolynomials

variable (K : Type*) [Field K]

private abbrev X := FreeAlgebra.ι K false
private abbrev Y := FreeAlgebra.ι K true

noncomputable def evalModel (a b : K) (n : ℕ) :
    FreeAlgebra K Bool →ₐ[K] Module.End K (MagicIndependence.V K n) :=
  FreeAlgebra.lift K fun j : Bool =>
    if j then MagicIndependence.shift K n else MagicIndependence.x K n a b

private theorem vanishes (a b : K) (n : ℕ) :
    definingIdeal K a b n ≤ TwoSidedIdeal.ker (evalModel K a b n) := by
  apply TwoSidedIdeal.span_le.mpr
  intro v hv
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
  change v ∈ TwoSidedIdeal.ker (evalModel K a b n)
  rw [TwoSidedIdeal.mem_ker]
  rcases hv with rfl | rfl | rfl
  · simpa [evalModel] using MagicIndependence.x_nilpotent K n a b
  · simpa [evalModel] using MagicIndependence.shift_nilpotent K n
  · simpa [evalModel, sub_eq_zero] using MagicIndependence.relation K n a b

noncomputable def model (a b : K) (n : ℕ) :
    Presentation K a b n →ₐ[K] Module.End K (MagicIndependence.V K n) where
  toFun := Quotient.lift (evalModel K a b n) fun u v huv => by
    have hm := vanishes K a b n (((definingIdeal K a b n).rel_iff u v).mp huv)
    simpa [TwoSidedIdeal.mem_ker, sub_eq_zero] using hm
  map_zero' := map_zero (evalModel K a b n)
  map_one' := map_one (evalModel K a b n)
  map_add' := by
    intro x y
    obtain ⟨x,rfl⟩ := Quotient.mk''_surjective x
    obtain ⟨y,rfl⟩ := Quotient.mk''_surjective y
    exact map_add (evalModel K a b n) _ _
  map_mul' := by
    intro x y
    obtain ⟨x,rfl⟩ := Quotient.mk''_surjective x
    obtain ⟨y,rfl⟩ := Quotient.mk''_surjective y
    exact map_mul (evalModel K a b n) _ _
  commutes' r := (evalModel K a b n).commutes r

/-- Distinct normal monomials are independent in the actual two-sided quotient. -/
theorem normal_independent (a b : K) (n : ℕ) :
    LinearIndependent K (fun p : Fin n × Fin n =>
      (((definingIdeal K a b n).ringCon.mk') ((Y K)^p.1.val*(X K)^p.2.val))) := by
  let eval := (LinearMap.applyₗ (MagicIndependence.e K n 0 0)).comp (model K a b n).toLinearMap
  apply LinearIndependent.of_comp eval
  have h (p : Fin n × Fin n) :
      model K a b n ((definingIdeal K a b n).ringCon.mk'
        ((Y K)^p.1.val*(X K)^p.2.val)) (MagicIndependence.e K n 0 0) =
        MagicIndependence.basis K n p := by
    change evalModel K a b n _ _ = _
    simpa [evalModel] using MagicIndependence.evaluates_to_basis K n a b p.1 p.2
  convert (MagicIndependence.basis K n).linearIndependent using 1
  funext p
  exact h p

theorem lower_dimension (a b : K) (n : ℕ) :
    n^2 ≤ Module.finrank K (Presentation K a b n) := by
  haveI := (magic_quotient K a b n).1
  simpa [pow_two] using (normal_independent K a b n).fintype_card_le_finrank

/-- The presentation has exactly the n² truncated normal monomials as a basis. -/
noncomputable def normal_basis (a b : K) (n : ℕ) :
    Basis (Fin n × Fin n) K (Presentation K a b n) := by
  let q : FreeAlgebra K Bool →ₐ[K] Presentation K a b n :=
    { (definingIdeal K a b n).ringCon.mk' with commutes' := fun _ => rfl }
  let x := q (X K)
  let y := q (Y K)
  have qzero (f : FreeAlgebra K Bool) (hf : f ∈ definingIdeal K a b n) : q f = 0 := by
    let I := definingIdeal K a b n
    change (↑f : I.ringCon.Quotient) = ↑(0 : FreeAlgebra K Bool)
    exact (RingCon.eq I.ringCon).mpr ((I.rel_iff f 0).mpr (by simpa only [sub_zero] using hf))
  have hx : x^n=0 := by
    rw [← map_pow]
    exact qzero _ (TwoSidedIdeal.subset_span (by simp [definingIdeal]))
  have hy : y^n=0 := by
    rw [← map_pow]
    exact qzero _ (TwoSidedIdeal.subset_span (by simp [definingIdeal]))
  have hxy : x*y = a • y^2 + b • (y^2*x) := by
    have hz := qzero (X K * Y K - (a • Y K ^ 2 + b • (Y K ^ 2 * X K)))
      (TwoSidedIdeal.subset_span (by simp [definingIdeal]))
    simpa only [map_sub, map_mul, map_add, map_pow, map_smul, sub_eq_zero, x, y] using hz
  have hgen : FreeAlgebra.lift K (fun z : Bool => if z then y else x) = q := by
    apply FreeAlgebra.hom_ext
    funext z
    cases z <;> simp [FreeAlgebra.lift_ι_apply, x, y]
  have hs : Function.Surjective q := Quotient.mk''_surjective
  have hspan := spanning x y a b hxy hx hy (hgen.symm ▸ hs)
  have hli : LinearIndependent K (fun ij : Fin n × Fin n => y^ij.1.val*x^ij.2.val) := by
    have hm (p : Fin n × Fin n) :
        y^p.1.val*x^p.2.val = q ((Y K)^p.1.val*(X K)^p.2.val) := by simp [x,y]
    simp_rw [hm]
    exact normal_independent K a b n
  exact Basis.mk hli (le_of_eq hspan.symm)

theorem exact_dimension (a b : K) (n : ℕ) :
    Module.finrank K (Presentation K a b n) = n^2 := by
  simpa [pow_two] using Module.finrank_eq_card_basis (normal_basis K a b n)

/-- The normal word of greatest allowed length survives, so the uniform
long-word cutoff in the presentation cannot be decreased. -/
theorem top_word_survives (a b : K) (n : ℕ) (hn : 0 < n) :
    (Y K)^(n-1)*(X K)^(n-1) ∉ definingIdeal K a b n := by
  intro h
  let i : Fin n := ⟨n-1, by omega⟩
  have hz := vanishes K a b n h
  change _ ∈ TwoSidedIdeal.ker (evalModel K a b n) at hz
  rw [TwoSidedIdeal.mem_ker] at hz
  have he := MagicIndependence.evaluates_to_basis K n a b i i
  have hf : evalModel K a b n ((Y K)^(n-1)*(X K)^(n-1))
      (MagicIndependence.e K n 0 0) = MagicIndependence.basis K n (i,i) := by
    simpa [evalModel, i] using he
  rw [hz,LinearMap.zero_apply] at hf
  exact ((MagicIndependence.basis K n).ne_zero (i,i)) hf.symm

#print axioms exact_dimension

end MagicPolynomials
