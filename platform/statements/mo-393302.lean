import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! Natural word-filtration formulation of the explicit higher-variable question.
A bound on the surviving word length implies finite dimensionality since the
alphabet is finite. The statement is saved locally for full formalisation. -/
namespace MagicPolynomials

variable (K : Type*) [Field K]

def powerRelations (r n : ℕ) (f : FreeAlgebra K (Fin r)) :
    Set (FreeAlgebra K (Fin r)) :=
  insert f (Set.range (fun i : Fin r => (FreeAlgebra.ι K i)^n))

def word (r : ℕ) (w : List (Fin r)) : FreeAlgebra K (Fin r) :=
  (w.map (FreeAlgebra.ι K)).prod

def noLinearOrConstantTerms (r : ℕ) (f : FreeAlgebra K (Fin r)) : Prop :=
  ∀ w : FreeMonoid (Fin r), (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff w ≠ 0 → 2 ≤ w.length

/-- Existence over the fixed base field. Long words lie in the presentation ideal exactly when a power of the generator ideal lies in it. This also bounds the dimension because only finitely many shorter words remain. -/
def higherVariableExists : Prop :=
  ∃ (r : ℕ) (_ : 3 ≤ r) (f : FreeAlgebra K (Fin r)),
    noLinearOrConstantTerms K r f ∧
      ∀ n : ℕ, 2 ≤ n → ∃ b : ℕ, 2 ≤ b ∧ ∀ w : List (Fin r), b ≤ w.length →
        word K r w ∈ TwoSidedIdeal.span (powerRelations K r n f)

end MagicPolynomials

namespace OMA.S_mo_393302

universe u

/-- The higher-variable existence question posed in MathOverflow 393302. -/
theorem main : ∃ (K : Type u) (k : Field K), @MagicPolynomials.higherVariableExists K k := by
  sorry

end OMA.S_mo_393302
