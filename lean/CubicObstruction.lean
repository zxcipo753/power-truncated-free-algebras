import Mathlib.Algebra.FreeAlgebra
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations

namespace CubicObstruction

abbrev F := ZMod 2
abbrev Mat := Matrix (Fin 3) (Fin 3) F

private def A : Mat := !![0,0,1; 1,0,0; 0,0,0]
private def B : Mat := !![1,1,0; 1,1,0; 0,1,0]
private def E : Mat := !![1,0,0; 0,1,0; 0,0,0]

private theorem nilpotent_A : A^3 = 0 := by decide
private theorem nilpotent_B : B^3 = 0 := by decide
private theorem relation : A^2 + A*B + A^2*B + A*B*A + A*B^2 = 0 := by decide
private theorem alternating_cube : (A*B)^3 = E := by decide
private theorem idem : E*E = E := by decide

private theorem positive_power_ne_zero (j : ℕ) : E^(j+1) ≠ 0 := by
  have h : E^(j+1) = E := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, idem]
  rw [h]
  decide

def x : FreeAlgebra F Bool := FreeAlgebra.ι F false
def y : FreeAlgebra F Bool := FreeAlgebra.ι F true

def polynomial : FreeAlgebra F Bool :=
  x^2 + x*y + x^2*y + x*y*x + x*y^2

def relations : Set (FreeAlgebra F Bool) := {x^3, y^3, polynomial}

/-- A cubic perturbation of the magic leading part x(x+y) over F₂
can admit arbitrarily long words in the polynomial quotient. -/
theorem long_word_survives (j : ℕ) :
    ((x*y)^3)^(j+1) ∉ TwoSidedIdeal.span relations := by
  let φ := FreeAlgebra.lift F (fun b : Bool => if b then B else A)
  have hx : φ x = A := by simp [φ, x, FreeAlgebra.lift_ι_apply]
  have hy : φ y = B := by simp [φ, y, FreeAlgebra.lift_ι_apply]
  have H : TwoSidedIdeal.span relations ≤ TwoSidedIdeal.ker φ.toRingHom := by
    apply TwoSidedIdeal.span_le.mpr
    intro z hz
    apply (TwoSidedIdeal.mem_ker φ.toRingHom).mpr
    change φ z = 0
    simp only [relations, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h | h
    · rw [h, map_pow, hx, nilpotent_A]
    · rw [h, map_pow, hy, nilpotent_B]
    · simp only [h, polynomial, map_add, map_pow, map_mul, hx, hy, relation]
  intro h
  have hh := (TwoSidedIdeal.mem_ker φ.toRingHom).mp (H h)
  change φ (((x*y)^3)^(j+1)) = 0 at hh
  simp only [map_pow, map_mul, hx, hy, alternating_cube] at hh
  exact positive_power_ne_zero j hh

#print axioms long_word_survives
end CubicObstruction
