import FreeFiltration
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Finite dimensionality of every truncated quotient follows from the
finite set of words shorter than the truncation index. -/

namespace WordDerivative
noncomputable section

variable {K α : Type*} [Field K]

/-- Words retained by the `m`-th truncation. -/
def ShortWord (α : Type*) (m : ℕ) := {w : FreeMonoid α // w.length < m}

instance [Finite α] (m : ℕ) : Finite (ShortWord α m) := by
  let encode : ShortWord α m → Σ n : Fin m, Fin n → α :=
    fun w => ⟨⟨w.val.length,w.property⟩,w.val.toList.get⟩
  let decode : (Σ n : Fin m, Fin n → α) → FreeMonoid α :=
    fun z => FreeMonoid.ofList (List.ofFn z.2)
  have undo (w : ShortWord α m) : decode (encode w) = w.val := by
    change FreeMonoid.ofList (List.ofFn w.val.toList.get) = w.val
    rw [List.ofFn_get]
    rfl
  exact Finite.of_injective encode (fun w v h => Subtype.ext (by
    simpa only [undo] using congrArg decode h))

/-- Coefficient extraction over all short words kills precisely the high
degree filtration. -/
def shortCoefficients (m : ℕ) : F K α →ₗ[K] (ShortWord α m → K) :=
  LinearMap.pi (fun w : ShortWord α m => Finsupp.lapply w.val)

theorem ker_shortCoefficients (m : ℕ) :
    LinearMap.ker (shortCoefficients (K:=K) (α:=α) m) = filtration m := by
  ext p
  rw [LinearMap.mem_ker, mem_filtration]
  change (fun w : ShortWord α m => p w.val) = 0 ↔ _
  exact ⟨fun h w hw => congrFun h ⟨w,hw⟩, fun h => funext (fun w => h w.val w.property)⟩

theorem finite_filtrationQuotient [Finite α] (m : ℕ) :
    FiniteDimensional K ((F K α) ⧸ (filtration (K:=K) (α:=α) m)) := by
  classical
  letI : Fintype (ShortWord α m) := Fintype.ofFinite _
  let C := shortCoefficients (K:=K) (α:=α) m
  have hker : filtration m = LinearMap.ker C := (ker_shortCoefficients m).symm
  exact FiniteDimensional.of_injective ((filtration m).liftQ C hker.le)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hker))

/-- Any quotient of the stage `m` space is finite dimensional. -/
theorem finite_truncated_quotient [Finite α] (m : ℕ)
    (S : Submodule K (F K α)) (h : filtration m ≤ S) :
    FiniteDimensional K ((F K α) ⧸ S) := by
  letI := finite_filtrationQuotient (K:=K) (α:=α) m
  exact FiniteDimensional.of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

/-- An upper bound on the length of surviving monomials forces the entire
corresponding homogeneous tail into the relation space. -/
theorem filtration_le_of_long_words (m : ℕ) (S : Submodule K (F K α))
    (h : ∀ w : FreeMonoid α, m ≤ w.length → Finsupp.single w (1 : K) ∈ S) :
    filtration m ≤ S := by
  intro p hp
  rw [← Finsupp.sum_single p]
  apply Submodule.sum_mem
  intro w hw
  have hl : m ≤ w.length := by
    by_contra! hlt
    exact Finsupp.mem_support_iff.mp hw (hp w hlt)
  have hs : (p w • Finsupp.single w (1 : K) : FreeMonoid α →₀ K) =
      Finsupp.single w (p w) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← hs]
  exact S.smul_mem (p w) (h w hl)

/-- Taking a further quotient cannot increase the dimension. -/
theorem quotient_finrank_anti {S T : Submodule K (F K α)}
    [FiniteDimensional K ((F K α) ⧸ S)] (h : S ≤ T) :
    Module.finrank K ((F K α) ⧸ T) ≤ Module.finrank K ((F K α) ⧸ S) := by
  have bound := (Submodule.factor h).finrank_range_le
  rwa [LinearMap.range_eq_top.mpr (Submodule.factor_surjective h), finrank_top] at bound

#print axioms finite_truncated_quotient
#print axioms filtration_le_of_long_words
end
end WordDerivative
