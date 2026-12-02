import FreeFiltration
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Quotient.Basic

namespace WordDerivative

open scoped BigOperators
noncomputable section
variable {K α : Type*} [Field K]

def idealSub (I : TwoSidedIdeal (F K α)) : Submodule K (F K α) where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := fun a b => I.add_mem a b
  smul_mem' := fun c p hp => by
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ p hp

def cutoff (I : TwoSidedIdeal (F K α)) (n : ℕ) : Submodule K (F K α) :=
  idealSub I ⊔ filtration n

abbrev Trunc (I : TwoSidedIdeal (F K α)) (n : ℕ) := F K α ⧸ cutoff I n

def truncate (I : TwoSidedIdeal (F K α)) (n : ℕ) : F K α →ₗ[K] Trunc I n :=
  (cutoff I n).mkQ

theorem truncate_surj (I : TwoSidedIdeal (F K α)) (n : ℕ) :
    Function.Surjective (truncate I n) := Submodule.mkQ_surjective _

@[simp] theorem truncate_zero_iff (I : TwoSidedIdeal (F K α)) (n : ℕ) (p : F K α) :
    truncate I n p = 0 ↔ p ∈ cutoff I n := Submodule.Quotient.mk_eq_zero _

theorem cutoff_zero (I : TwoSidedIdeal (F K α)) : cutoff I 0 = ⊤ := by
  simp [cutoff, filtration_zero]

theorem cutoff_mul {I : TwoSidedIdeal (F K α)} {m n : ℕ} {p q : F K α}
    (hp : p ∈ cutoff I m) (hq : q ∈ filtration n) : p*q ∈ cutoff I (m+n) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hp
  rw [add_mul]
  apply Submodule.add_mem
  · exact Submodule.mem_sup_left (I.mul_mem_right _ q hu)
  · exact Submodule.mem_sup_right (filtration_mul hv hq)

/-- A right multiplication whose order is sufficient to descend to the cutoffs. -/
def cutMul (I : TwoSidedIdeal (F K α)) (m n d : ℕ) (q : F K α)
    (hq : q ∈ filtration d) (hm : n ≤ m+d) : Trunc I m →ₗ[K] Trunc I n :=
  (cutoff I m).liftQ ((truncate I n).comp (LinearMap.mulRight K q)) (by
    intro p hp
    change truncate I n (p*q) = 0
    apply (truncate_zero_iff I n _).mpr
    exact sup_le_sup_left (filtration_anti hm) _ (cutoff_mul hp hq))

@[simp] theorem cutMul_mk (I : TwoSidedIdeal (F K α)) (m n d : ℕ) (q : F K α)
    (hq : q ∈ filtration d) (hm : n ≤ m+d) (p : F K α) :
    cutMul I m n d q hq hm (truncate I m p) = truncate I n (p*q) := rfl

variable [Fintype α] [DecidableEq α]

private def letterMap (I : TwoSidedIdeal (F K α)) (m : ℕ) (i : α) :
    Trunc I m →ₗ[K] Trunc I (m+1) :=
  cutMul I m (m+1) 1 (letter i) (filtration_letter i) le_rfl

/-- The truncated last-letter presentation map, including the constant term. -/
def mu (I : TwoSidedIdeal (F K α)) (m : ℕ) :
    (K × (α → Trunc I m)) →ₗ[K] Trunc I (m+1) where
  toFun v := v.1 • truncate I (m+1) 1 + ∑ i, letterMap I m i (v.2 i)
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, map_add, Finset.sum_add_distrib]
    abel
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add, map_smul,
      Finset.smul_sum, RingHom.id_apply, smul_smul]
    rfl

omit [DecidableEq α] in
theorem mu_mk (I : TwoSidedIdeal (F K α)) (m : ℕ) (c : K) (v : α → F K α) :
    mu I m (c, fun i => truncate I m (v i)) =
      truncate I (m+1) (MonoidAlgebra.single 1 c + ∑ i, v i * letter i) := by
  change c • truncate I (m+1) 1 +
    (∑ i, cutMul I m (m+1) 1 (letter i) (filtration_letter i) le_rfl (truncate I m (v i))) =
      truncate I (m+1) (MonoidAlgebra.single 1 c + ∑ i, v i * letter i)
  have he : (MonoidAlgebra.single 1 c : F K α) = c • (1 : F K α) := by
    rw [Algebra.smul_def, mul_one]
    rfl
  rw [he, map_add, map_smul, map_sum]
  simp only [cutMul_mk]

theorem mu_surj (I : TwoSidedIdeal (F K α)) (m : ℕ) :
    Function.Surjective (mu I m) := by
  intro z
  obtain ⟨p,rfl⟩ := truncate_surj I (m+1) z
  refine ⟨(constant p, fun i => truncate I m (tail i p)),?_⟩
  rw [mu_mk, ← decompose]

end
end WordDerivative
