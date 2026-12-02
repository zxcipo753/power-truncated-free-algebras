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
  ∀ w : FreeMonoid (Fin r), (FreeAlgebra.equivMonoidAlgebraFreeMonoid f) w ≠ 0 → 2 ≤ w.length

/-- This is the existence question about three or more generators.
Its negation follows from the higher-variable obstruction in the proof note. -/
def higherVariableExists : Prop :=
  ∃ (r : ℕ) (_ : 3 ≤ r) (f : FreeAlgebra K (Fin r)),
    noLinearOrConstantTerms K r f ∧
      ∀ n : ℕ, 2 ≤ n → ∃ b : ℕ, 2 ≤ b ∧ ∀ w : List (Fin r), b ≤ w.length →
        word K r w ∈ TwoSidedIdeal.span (powerRelations K r n f)

end MagicPolynomials
