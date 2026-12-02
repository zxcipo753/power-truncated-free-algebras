import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.List.Induction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Last-letter decomposition in the free monoid algebra. -/
noncomputable section
namespace WordDerivative
open scoped BigOperators

variable {K α : Type*} [Field K]
abbrev F (K α : Type*) [Field K] := MonoidAlgebra K (FreeMonoid α)

def letter (i : α) : F K α := Finsupp.single (FreeMonoid.of i) 1
def suffix (i : α) (w : FreeMonoid α) : FreeMonoid α := w * FreeMonoid.of i

theorem suffix_injective (i : α) : Function.Injective (suffix i) := by
  intro u v h
  apply FreeMonoid.toList.injective
  apply List.append_left_injective [i]
  exact congrArg FreeMonoid.toList h

theorem suffix_disjoint {i j : α} (hij : i ≠ j) (u v : FreeMonoid α) :
    suffix i u ≠ suffix j v := by
  intro h
  have e : u.toList ++ [i] = v.toList ++ [j] := congrArg FreeMonoid.toList h
  have er := congrArg List.reverse e
  simp at er
  exact hij er.1

def tail (i : α) : F K α →ₗ[K] F K α :=
  Finsupp.lcomapDomain (suffix i) (suffix_injective i)

@[simp] theorem tail_apply (i : α) (p : F K α) (w : FreeMonoid α) :
    tail i p w = p (suffix i w) := rfl

def constant (p : F K α) : K := p 1

theorem mul_letter (p : F K α) (i : α) :
    p * letter i = Finsupp.mapDomain (suffix i) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [add_mul, Finsupp.mapDomain_add, hp, hq]
  | single w c =>
      rw [Finsupp.mapDomain_single]
      change (MonoidAlgebra.single w c : F K α) * MonoidAlgebra.single _ 1 = _
      rw [MonoidAlgebra.single_mul_single, mul_one]
      rfl

theorem extract (p : F K α) (i : α) : tail i (p * letter i) = p := by
  ext w
  rw [tail_apply, mul_letter, Finsupp.mapDomain_apply (suffix_injective i)]

theorem extract_other (p : F K α) {i j : α} (hij : i ≠ j) :
    tail i (p * letter j) = 0 := by
  ext w
  rw [tail_apply, mul_letter]
  exact Finsupp.mapDomain_notin_range _ _ (fun ⟨v, hv⟩ => suffix_disjoint hij w v hv.symm)

private theorem last_letter (w : FreeMonoid α) :
    w = 1 ∨ ∃ i u, w = suffix i u := by
  induction h : w.toList using List.reverseRecOn with
  | nil =>
      left
      exact FreeMonoid.toList.injective h
  | append_singleton u i _ =>
      right
      exact ⟨i,FreeMonoid.ofList u,FreeMonoid.toList.injective (by simpa [suffix] using h)⟩

private theorem nonempty_suffix (i : α) (w : FreeMonoid α) : suffix i w ≠ 1 := by
  intro h
  have hlen := congrArg (fun w : FreeMonoid α => w.toList.length) h
  simp [suffix] at hlen

variable [Fintype α] [DecidableEq α]

/-- Every polynomial is its constant term plus the terms grouped by last letter. -/
theorem decompose (p : F K α) :
    p = MonoidAlgebra.single (1 : FreeMonoid α) (constant p) + ∑ i, tail i p * letter (K:=K) i := by
  ext w
  rcases last_letter w with rfl | ⟨i,u,rfl⟩
  · have hz (j : α) : (tail j p * letter (K:=K) j) 1 = 0 := by
      rw [mul_letter]
      exact Finsupp.mapDomain_notin_range _ _ (fun ⟨v,hv⟩ => nonempty_suffix j v hv)
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finset_sum_apply]
    simp [constant, hz]
  · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (nonempty_suffix i u).symm,
      zero_add, Finsupp.finset_sum_apply,
      Finset.sum_eq_single i]
    · rw [mul_letter, Finsupp.mapDomain_apply (suffix_injective i), tail_apply]
    · intro j _ hji
      rw [mul_letter]
      exact Finsupp.mapDomain_notin_range _ _ (fun ⟨v,hv⟩ => suffix_disjoint hji v u hv)
    · simp

omit [DecidableEq α] in
theorem tail_sum_letters (v : α → F K α) (i : α) :
    tail i (∑ j, v j * letter j) = v i := by
  classical
  rw [map_sum, Finset.sum_eq_single i, extract]
  · intro j _ hji
    exact extract_other (v j) hji.symm
  · simp

theorem product_tail (u v : F K α) (i : α) :
    tail i (u * v) = constant v • tail i u + u * tail i v := by
  have h := congrArg (fun p : F K α => tail i (u * p)) (decompose v)
  change tail i (u*v) =
    tail i (u * (MonoidAlgebra.single 1 (constant v) + ∑ j, tail j v * letter j)) at h
  rw [h, mul_add, map_add, Finset.mul_sum]
  have he : (MonoidAlgebra.single 1 (constant v) : F K α) =
      algebraMap K (F K α) (constant v) := rfl
  rw [he, ← Algebra.commutes, ← Algebra.smul_def, map_smul]
  simp_rw [← mul_assoc, tail_sum_letters]

end WordDerivative
