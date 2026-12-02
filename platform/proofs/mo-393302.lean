import OMAStatements.S_mo_393302
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.List.Induction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finite.Sigma

/-! ## WordDerivative -/

/-! Last-letter decomposition in the free monoid algebra. -/
noncomputable section
namespace WordDerivative
open scoped BigOperators

variable {K α : Type*} [Field K]
abbrev F (K α : Type*) [Field K] := MonoidAlgebra K (FreeMonoid α)

def letter (i : α) : F K α := MonoidAlgebra.single (FreeMonoid.of i) 1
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
  (MonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap.comp
    ((Finsupp.lcomapDomain (suffix i) (suffix_injective i)).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap)

@[simp] theorem tail_apply (i : α) (p : F K α) (w : FreeMonoid α) :
    (tail i p).coeff w = p.coeff (suffix i w) := rfl

def constant (p : F K α) : K := p.coeff 1

theorem mul_letter (p : F K α) (i : α) :
    (p * letter i).coeff = Finsupp.mapDomain (suffix i) p.coeff := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [add_mul, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, hp, hq]
  | single w c =>
      simp [letter, MonoidAlgebra.single_mul_single,Finsupp.mapDomain_single,suffix]

theorem extract (p : F K α) (i : α) : tail i (p * letter i) = p := by
  ext w
  rw [tail_apply, mul_letter, Finsupp.mapDomain_apply (suffix_injective i)]

theorem extract_other (p : F K α) {i j : α} (hij : i ≠ j) :
    tail i (p * letter j) = 0 := by
  ext w
  rw [tail_apply, mul_letter]
  exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨v, hv⟩ => suffix_disjoint hij w v hv.symm)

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

omit [DecidableEq α] in
/-- Every polynomial is its constant term plus the terms grouped by last letter. -/
theorem decompose (p : F K α) :
    p = MonoidAlgebra.single (1 : FreeMonoid α) (constant p) + ∑ i, tail i p * letter (K:=K) i := by
  ext w
  rcases last_letter w with rfl | ⟨i,u,rfl⟩
  · have hz (j : α) : (tail j p * letter (K:=K) j).coeff 1 = 0 := by
      rw [mul_letter]
      exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨v,hv⟩ => nonempty_suffix j v hv)
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp [constant, hz]
  · rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (nonempty_suffix i u),
      zero_add, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single i]
    · rw [mul_letter, Finsupp.mapDomain_apply (suffix_injective i), tail_apply]
    · intro j _ hji
      rw [mul_letter]
      exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨v,hv⟩ => suffix_disjoint hji v u hv)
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

/-! ## FreeFiltration -/

namespace WordDerivative
open scoped BigOperators
noncomputable section

variable {K α : Type*} [Field K]

def filtration (m : ℕ) : Submodule K (F K α) where
  carrier := {p | ∀ w : FreeMonoid α, w.length < m → p.coeff w = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq w hw
    change (p+q).coeff w = 0
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hp w hw, hq w hw, add_zero]
  smul_mem' := by
    intro c p hp w hw
    change (c • p).coeff w = 0
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hp w hw, mul_zero]

theorem mem_filtration {m : ℕ} {p : F K α} :
    p ∈ filtration m ↔ ∀ w : FreeMonoid α, w.length < m → p.coeff w = 0 := Iff.rfl

theorem length_suffix (i : α) (w : FreeMonoid α) :
    (suffix i w).length = w.length + 1 := by
  simp [suffix, FreeMonoid.length_mul]

theorem filtration_zero : (filtration (K:=K) (α:=α) 0) = ⊤ := by
  apply eq_top_iff.mpr
  intro p _
  exact mem_filtration.mpr (by simp)

theorem filtration_anti {m n : ℕ} (hmn : m ≤ n) :
    filtration (K:=K) (α:=α) n ≤ filtration m := by
  intro p hp
  exact fun w hw => hp w (lt_of_lt_of_le hw hmn)

theorem filtration_mul {m n : ℕ} {p q : F K α}
    (hp : p ∈ filtration m) (hq : q ∈ filtration n) :
    p*q ∈ filtration (m+n) := by
  classical
  apply mem_filtration.mpr
  intro w hw
  by_contra hn
  have hmem : w ∈ (p*q).coeff.support := Finsupp.mem_support_iff.mpr hn
  obtain ⟨u,hu,v,hv,he⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset p q hmem)
  have hu' : m ≤ u.length := by
    by_contra! h
    exact Finsupp.mem_support_iff.mp hu (hp u h)
  have hv' : n ≤ v.length := by
    by_contra! h
    exact Finsupp.mem_support_iff.mp hv (hq v h)
  rw [← he, FreeMonoid.length_mul] at hw
  omega

theorem filtration_tail {m : ℕ} {p : F K α} (hp : p ∈ filtration (m+1)) (i : α) :
    tail i p ∈ filtration m := by
  intro w hw
  rw [tail_apply]
  exact hp _ (by rw [length_suffix]; omega)

theorem filtration_letter (i : α) : (letter i : F K α) ∈ filtration 1 := by
  classical
  intro w hw
  rw [letter, MonoidAlgebra.coeff_single]
  apply Finsupp.single_eq_of_ne
  intro h
  rw [h] at hw
  simp at hw

theorem filtration_constant {p : F K α} (hp : p ∈ filtration 1) : constant p = 0 :=
  hp 1 (by simp)

def filtrationIdeal (m : ℕ) : TwoSidedIdeal (F K α) :=
  let J := (filtration (K:=K) (α:=α) m)
  TwoSidedIdeal.mk' (J : Set (F K α))
    J.zero_mem
    (fun hp hq => J.add_mem hp hq)
    (fun hp => J.neg_mem hp)
    (fun {a _} hb => by
      have ha : a ∈ filtration 0 := by simp [filtration_zero]
      simpa using filtration_mul ha hb)
    (fun {_ b} ha => by
      have hb : b ∈ filtration 0 := by simp [filtration_zero]
      simpa using filtration_mul ha hb)

theorem mem_filtrationIdeal {m : ℕ} {p : F K α} :
    p ∈ filtrationIdeal m ↔ p ∈ filtration m := by
  unfold filtrationIdeal
  change p ∈ ((TwoSidedIdeal.mk' _ _ _ _ _ _ : TwoSidedIdeal (F K α)) : Set (F K α)) ↔ _
  rw [TwoSidedIdeal.coe_mk']
  rfl

end
end WordDerivative

/-! ## RelatorDerivative -/

namespace WordDerivative

noncomputable section
variable {K α : Type*} [Field K] [Fintype α] [DecidableEq α]

/-- The vector of coefficients of the distinct last letters. -/
def derivative (p : F K α) : α → F K α := fun i => tail i p

def idealVectors (I : TwoSidedIdeal (F K α)) : Submodule (F K α) (α → F K α) where
  carrier := {v | ∀ i, v i ∈ I}
  zero_mem' := fun _ => I.zero_mem
  add_mem' := fun hp hq i => I.add_mem (hp i) (hq i)
  smul_mem' := fun a _ hp i => I.mul_mem_left a _ (hp i)

def relatorVectors (S : Set (F K α)) : Submodule (F K α) (α → F K α) :=
  Submodule.span (F K α) (derivative '' S)

omit [Fintype α] [DecidableEq α] in
theorem derivative_zero : derivative (0 : F K α) = 0 := by
  ext i w
  simp [derivative]

omit [Fintype α] [DecidableEq α] in
theorem derivative_add (p q : F K α) : derivative (p+q) = derivative p+derivative q := by
  ext i w
  simp [derivative, MonoidAlgebra.coeff_add, Finsupp.add_apply]

omit [Fintype α] [DecidableEq α] in
theorem derivative_neg (p : F K α) : derivative (-p) = -derivative p := by
  ext i w
  simp [derivative, MonoidAlgebra.coeff_neg, Finsupp.neg_apply]

/-- Last-letter vectors of relations are generated by those of the defining
relators after reduction modulo the ideal in each coordinate. -/
theorem derivative_span {S : Set (F K α)} (hS : S ⊆ (↑(filtration (K:=K) (α:=α) 1) : Set (F K α)))
    {p : F K α} (hp : p ∈ TwoSidedIdeal.span S) :
    derivative p ∈ relatorVectors S ⊔ idealVectors (TwoSidedIdeal.span S) := by
  let I := TwoSidedIdeal.span S
  let M := relatorVectors S ⊔ idealVectors I
  have HI : I ≤ filtrationIdeal 1 :=
    TwoSidedIdeal.span_le.mpr (fun _ h => mem_filtrationIdeal.mpr (hS h))
  have hc {v : F K α} (hv : v ∈ I) : constant v = 0 :=
    filtration_constant (mem_filtrationIdeal.mp (HI hv))
  change derivative p ∈ M
  induction hp using TwoSidedIdeal.span_induction with
  | mem p hp =>
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨p,hp,rfl⟩)
  | zero =>
      rw [derivative_zero]
      exact M.zero_mem
  | add p q hp hq ihp ihq =>
      rw [derivative_add]
      exact M.add_mem ihp ihq
  | neg p hp ih =>
      rw [derivative_neg]
      exact M.neg_mem ih
  | left_absorb a p hp ih =>
      have hh : derivative (a*p) = a • derivative p := by
        funext i
        simp [derivative, product_tail, hc hp, smul_eq_mul]
      rw [hh]
      exact M.smul_mem a ih
  | right_absorb a p hp ih =>
      have hh : derivative (p*a) =
          algebraMap K (F K α) (constant a) • derivative p + fun i => p * tail i a := by
        funext i
        simp [derivative, product_tail, smul_eq_mul, Algebra.smul_def]
      rw [hh]
      exact M.add_mem (M.smul_mem _ ih) (Submodule.mem_sup_right (fun i => I.mul_mem_right _ _ hp))

end
end WordDerivative

/-! ## TruncatedArithmetic -/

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
    have hcut : cutoff I (m+d) ≤ cutoff I n := sup_le_sup_left (filtration_anti hm) _
    exact hcut (cutoff_mul hp hq))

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

/-! ## TruncatedRelators -/

namespace WordDerivative
open scoped BigOperators
noncomputable section

variable {K α : Type*} [Field K] [Fintype α] [DecidableEq α]

def powerRelators (f : F K α) (n : ℕ) : Set (F K α) :=
  insert f (Set.range fun i : α => letter i ^ n)

abbrev relationIdeal (f : F K α) (n : ℕ) := TwoSidedIdeal.span (powerRelators f n)

omit [Fintype α] [DecidableEq α] in
theorem power_filtration (i : α) (n : ℕ) :
    (letter i : F K α)^n ∈ filtration n := by
  induction n with
  | zero => simp [filtration_zero]
  | succ n ih =>
      rw [pow_succ]
      exact filtration_mul ih (filtration_letter i)

private def tailProduct (I : TwoSidedIdeal (F K α)) (m d : ℕ)
    (hd : 0 < d) (f : F K α) (hf : f ∈ filtration d) (i : α) :
    Trunc I (m+1-d) →ₗ[K] Trunc I m := by
  have hdf : d - 1 + 1 = d := by omega
  have hfd : f ∈ filtration (d - 1 + 1) := hdf ▸ hf
  exact cutMul I (m+1-d) m (d-1) (tail i f) (filtration_tail hfd i) (by omega)

/-- The map generated by the last-letter vectors of the relators, cut at the
maximum orders that can contribute. -/
def rho (f : F K α) (n d m : ℕ) (hn : 0 < n) (hd : 0 < d) (hf : f ∈ filtration d) :
    (Trunc (relationIdeal f n) (m+1-d) × (α → Trunc (relationIdeal f n) (m+1-n))) →ₗ[K]
      K × (α → Trunc (relationIdeal f n) m) where
  toFun cs :=
    (0, fun i => tailProduct (relationIdeal f n) m d hd f hf i cs.1 +
      ∑ j, tailProduct (relationIdeal f n) m n hn (letter j^n) (power_filtration j n) i (cs.2 j))
  map_add' a b := by
    ext i
    · simp
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
      abel
  map_smul' c v := by
    ext i
    · simp
    · simp [Finset.smul_sum, smul_add]

omit [DecidableEq α] in
theorem rho_mk (f : F K α) (n d m : ℕ) (hn : 0 < n) (hd : 0 < d) (hf : f ∈ filtration d)
    (c : F K α) (v : α → F K α) :
    rho f n d m hn hd hf (truncate (relationIdeal f n) (m+1-d) c,
      fun j => truncate (relationIdeal f n) (m+1-n) (v j)) =
    (0, fun i => truncate (relationIdeal f n) m
      (c * tail i f + ∑ j, v j * tail i (letter j^n))) := by
  change (0, fun i =>
    tailProduct (relationIdeal f n) m d hd f hf i (truncate (relationIdeal f n) (m+1-d) c) +
      ∑ j, tailProduct (relationIdeal f n) m n hn (letter j^n) (power_filtration j n) i
        (truncate (relationIdeal f n) (m+1-n) (v j))) = _
  simp [tailProduct, map_sum]

omit [DecidableEq α] in
private theorem constant_sum_letters (c : K) (v : α → F K α) :
    constant (MonoidAlgebra.single 1 c + ∑ j, v j * letter j) = c := by
  have hz (j : α) : (v j * letter (K:=K) j).coeff 1 = 0 := by
    rw [mul_letter]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨u,hu⟩
    have h := congrArg FreeMonoid.length hu
    simp [length_suffix] at h
  unfold constant
  rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_eq_same, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [hz]

omit [Fintype α] [DecidableEq α] in
private theorem tail_constant (c : K) (i : α) :
    tail i (MonoidAlgebra.single 1 c : F K α) = 0 := by
  ext w
  rw [tail_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  apply Finsupp.single_eq_of_ne
  intro h
  have hh := congrArg FreeMonoid.length h
  simp [length_suffix] at hh

private theorem derivative_representation (f : F K α) (n d : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hf : f ∈ filtration d)
    (u : F K α) (hu : u ∈ relationIdeal f n) :
    ∃ (c : F K α) (q : α → F K α) (e : α → F K α),
      (∀ i, e i ∈ relationIdeal f n) ∧
      ∀ i, tail i u = c * tail i f + (∑ j, q j * tail i (letter j^n)) + e i := by
  have hg : powerRelators f n ⊆ (↑(filtration (K:=K) (α:=α) 1) : Set (F K α)) := by
    intro a ha
    rcases ha with rfl | ⟨j,rfl⟩
    · exact filtration_anti hd hf
    · exact filtration_anti hn (power_filtration j n)
  obtain ⟨v,hv,e,he,eqn⟩ := Submodule.mem_sup.mp (derivative_span hg hu)
  change v ∈ Submodule.span _ (derivative '' insert f (Set.range _)) at hv
  rw [Set.image_insert_eq, ← Set.range_comp, Submodule.span_insert] at hv
  obtain ⟨s,hs,w,hw,hvw⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hs
  obtain ⟨q,hq⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=F K α)).mp hw
  rw [← hq] at hvw
  refine ⟨c,q,e,he,fun i => ?_⟩
  change derivative u i = _
  rw [← eqn, ← hvw]
  simp [derivative, smul_eq_mul, Finset.sum_apply]

/-- The relators cover the entire kernel of the cutoff presentation map. -/
theorem rho_covers (f : F K α) (n d m : ℕ) (hn : 0 < n) (hd : 0 < d) (hf : f ∈ filtration d) :
    LinearMap.ker (mu (relationIdeal f n) m) ≤ LinearMap.range (rho f n d m hn hd hf) := by
  classical
  let I := relationIdeal f n
  intro pair hp
  rcases pair with ⟨c, xs⟩
  choose ys hys using fun i => truncate_surj I m (xs i)
  have heq : xs = fun i => truncate I m (ys i) := funext (fun i => (hys i).symm)
  subst xs
  rw [LinearMap.mem_ker, mu_mk, truncate_zero_iff] at hp
  let p : F K α := MonoidAlgebra.single 1 c + ∑ j, ys j * letter j
  obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hp
  change u+v=p at huv
  have hI : I ≤ filtrationIdeal 1 := TwoSidedIdeal.span_le.mpr (by
    intro z hz
    apply mem_filtrationIdeal.mpr
    rcases hz with rfl | ⟨j,rfl⟩
    · exact filtration_anti hd hf
    · exact filtration_anti hn (power_filtration j n))
  have hc : c=0 := by
    rw [← constant_sum_letters c ys]
    change constant p = 0
    rw [← huv]
    exact filtration_constant ((filtration 1).add_mem (mem_filtrationIdeal.mp (hI hu))
      (filtration_anti (Nat.succ_le_succ (Nat.zero_le _)) hv))
  obtain ⟨q,qs,e,he,hder⟩ := derivative_representation f n d hn hd hf u hu
  refine ⟨(truncate I (m+1-d) q, fun j => truncate I (m+1-n) (qs j)),?_⟩
  rw [rho_mk]
  apply Prod.ext hc.symm
  funext i
  have hv' : truncate I m (tail i v) = 0 :=
    (truncate_zero_iff I m _).mpr (Submodule.mem_sup_right (filtration_tail hv i))
  have he' : truncate I m (e i) = 0 :=
    (truncate_zero_iff I m _).mpr (Submodule.mem_sup_left (he i))
  have ht : tail i p = ys i := by
    dsimp [p]
    rw [map_add, tail_constant, tail_sum_letters, zero_add]
  change truncate I m _ = truncate I m (ys i)
  rw [← ht, ← huv]
  simp only [map_add, hv', add_zero]
  rw [hder]
  simp only [map_add, he', add_zero]

end
end WordDerivative

/-! ## FilteredGrowth -/

/-! The analytic implication of the cumulative Golod--Shafarevich inequality.
Here the index starts at zero; a delay drops all negative indices. -/
namespace MagicPolynomials.FilteredGrowth

/-- Shift a sequence to the right, inserting zeros in its first `k` positions. -/
def delay (k : ℕ) (H : ℕ → ℝ) (i : ℕ) : ℝ :=
  if k ≤ i then H (i-k) else 0

private theorem delayed_series {t : ℝ} {H : ℕ → ℝ}
    (h : Summable (fun i : ℕ => t^i * H i)) (k : ℕ) :
    Summable (fun i : ℕ => t^i * delay k H i) ∧
      (∑' i : ℕ, t^i * delay k H i) = t^k * (∑' i : ℕ, t^i * H i) := by
  have htail (i : ℕ) : t^(i+k) * delay k H (i+k) = t^k * (t^i * H i) := by
    rw [delay, if_pos (Nat.le_add_left k i), Nat.add_sub_cancel, pow_add]
    ring
  have hdel : Summable (fun i : ℕ => t^i * delay k H i) :=
    (summable_nat_add_iff k).mp ((h.mul_left (t^k)).congr (fun i => (htail i).symm))
  refine ⟨hdel, ?_⟩
  have hhead : ∑ i ∈ Finset.range k, t^i * delay k H i = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    simp [delay, not_le.mpr (Finset.mem_range.mp hi)]
  rw [← hdel.sum_add_tsum_nat_add k, hhead, zero_add]
  simpa only [htail] using h.tsum_mul_left (t^k)

/-- A bounded, nonnegative cumulative dimension sequence cannot satisfy the
recurrence when the presentation polynomial is nonpositive at an interior
point of the geometric series' convergence interval. -/
theorem unbounded_of_recurrence (H : ℕ → ℝ) (r : ℝ) (d n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hpos : ∀ i, 0 ≤ H i)
    (hrec : ∀ i, 1 + r * delay 1 H i - delay d H i - r * delay n H i ≤ H i)
    (hpoly : 1 - r * t + t^d + r * t^n ≤ 0) :
    ¬ ∃ B : ℝ, ∀ i, H i ≤ B := by
  rintro ⟨B,hB⟩
  have hgeom : Summable (fun i : ℕ => t^i) := summable_geometric_of_lt_one ht0 ht1
  have hser : Summable (fun i : ℕ => t^i * H i) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg ht0 i) (hpos i)) _
      ((hgeom.mul_left B).congr fun i => mul_comm B (t^i))
    intro i
    exact mul_le_mul_of_nonneg_left (hB i) (pow_nonneg ht0 i)
  obtain ⟨hs1,ht1'⟩ := delayed_series hser 1
  obtain ⟨hsd,htd⟩ := delayed_series hser d
  obtain ⟨hsn,htn⟩ := delayed_series hser n
  have hsum := Summable.tsum_le_tsum
    (fun i => show t^i + r * (t^i * delay 1 H i) -
      t^i * delay d H i - r * (t^i * delay n H i) ≤ t^i * H i from by
      have expand : t^i * (1 + r * delay 1 H i - delay d H i - r * delay n H i) =
          t^i + r * (t^i * delay 1 H i) - t^i * delay d H i -
          r * (t^i * delay n H i) := by ring
      rw [← expand]
      exact mul_le_mul_of_nonneg_left (hrec i) (pow_nonneg ht0 i))
    (((hgeom.add (hs1.mul_left r)).sub hsd).sub (hsn.mul_left r)) hser
  rw [Summable.tsum_sub ((hgeom.add (hs1.mul_left r)).sub hsd) (hsn.mul_left r),
    Summable.tsum_sub (hgeom.add (hs1.mul_left r)) hsd,
    Summable.tsum_add hgeom (hs1.mul_left r), hs1.tsum_mul_left, hsn.tsum_mul_left,
    ht1', htd, htn, pow_one, tsum_geometric_of_lt_one ht0 ht1] at hsum
  let S := ∑' i : ℕ, t^i * H i
  have hS : 0 ≤ S := tsum_nonneg (fun i => mul_nonneg (pow_nonneg ht0 i) (hpos i))
  have hterm : (1 - r * t + t^d + r*t^n) * S ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hpoly hS
  have hgap : 0 < (1-t)⁻¹ := inv_pos.mpr (by linarith)
  change (1-t)⁻¹ + r * (t*S) - t^d*S - r*(t^n*S) ≤ S at hsum
  nlinarith only [hsum,hterm,hgap]

/-- The presentation with at least three generators and fourth-power
relations cannot have bounded cumulative growth. -/
theorem three_generators (H : ℕ → ℝ) (r : ℕ) (hr : 3 ≤ r)
    (hpos : ∀ i, 0 ≤ H i)
    (hrec : ∀ i, 1 + (r : ℝ) * delay 1 H i - delay 2 H i -
      (r : ℝ) * delay 4 H i ≤ H i) :
    ¬ ∃ B : ℝ, ∀ i, H i ≤ B := by
  apply unbounded_of_recurrence H r 2 4 (t := 1/2) (by norm_num) (by norm_num) hpos hrec
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  norm_num
  linarith only [hr']

/-- Two generators and no quadratic relator already force unbounded
cumulative growth when the two truncations are in degree ten. -/
theorem two_generators_no_quadratic (H : ℕ → ℝ)
    (hpos : ∀ i, 0 ≤ H i)
    (hrec : ∀ i, 1 + (2 : ℝ) * delay 1 H i - delay 3 H i -
      (2 : ℝ) * delay 10 H i ≤ H i) :
    ¬ ∃ B : ℝ, ∀ i, H i ≤ B := by
  apply unbounded_of_recurrence H 2 3 10 (t := 2/3)
    (by norm_num) (by norm_num) hpos hrec
  norm_num

end MagicPolynomials.FilteredGrowth

/-! ## FilteredRank -/

/-! Finite-dimensional rank bounds for truncated presentation complexes.
The relator map is permitted to have a kernel. Its domain bounds the
dimension of all dependencies among the augmentation and letter columns. -/
namespace MagicPolynomials.FilteredRank

variable {K V W R Z : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup R] [Module K R] [FiniteDimensional K R]
  [AddCommGroup Z] [Module K Z]

omit [FiniteDimensional K W] in
/-- A surjective presentation map with kernel covered by the relator columns
gives the basic finite-dimensional inequality. -/
theorem rank_bound (μ : V →ₗ[K] W) (ρ : R →ₗ[K] V)
    (hμ : Function.Surjective μ) (hρ : LinearMap.ker μ ≤ LinearMap.range ρ) :
    Module.finrank K V ≤ Module.finrank K W + Module.finrank K R := by
  have h := μ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hμ, finrank_top] at h
  have hker := (Submodule.finrank_mono hρ).trans ρ.finrank_range_le
  omega

/-- Variant with the augmentation kept separate from the letter columns. -/
theorem augmented_rank_bound (μ : V →ₗ[K] W) (ρ : R →ₗ[K] V) (ε : W →ₗ[K] Z)
    (hε : Function.Surjective ε) (hexact : LinearMap.ker ε = LinearMap.range μ)
    (hρ : LinearMap.ker μ ≤ LinearMap.range ρ) :
    Module.finrank K V + Module.finrank K Z ≤ Module.finrank K W + Module.finrank K R := by
  have h₁ := μ.finrank_range_add_finrank_ker
  have h₂ := ε.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hε, finrank_top, hexact] at h₂
  have hker := (Submodule.finrank_mono hρ).trans ρ.finrank_range_le
  omega

variable {D L P : Type*}
  [AddCommGroup D] [Module K D] [FiniteDimensional K D]
  [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  [AddCommGroup P] [Module K P] [FiniteDimensional K P]

omit [FiniteDimensional K W] in
/-- The source consists of one scalar column and `r` letter columns.
The relations contribute one general-relator column and `r` power columns. -/
theorem presentation_rank (r : ℕ)
    (μ : (K × (Fin r → D)) →ₗ[K] W)
    (ρ : (L × (Fin r → P)) →ₗ[K] (K × (Fin r → D)))
    (hμ : Function.Surjective μ) (hρ : LinearMap.ker μ ≤ LinearMap.range ρ) :
    1 + r * Module.finrank K D ≤
      Module.finrank K W + Module.finrank K L + r * Module.finrank K P := by
  have h := rank_bound μ ρ hμ hρ
  simpa only [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, add_assoc] using h

/-- A scalar augmentation, supplied separately, also suffices. -/
theorem augmented_presentation_rank (r : ℕ)
    (μ : (Fin r → D) →ₗ[K] W) (ρ : (L × (Fin r → P)) →ₗ[K] (Fin r → D))
    (ε : W →ₗ[K] K) (hε : Function.Surjective ε)
    (hexact : LinearMap.ker ε = LinearMap.range μ)
    (hρ : LinearMap.ker μ ≤ LinearMap.range ρ) :
    1 + r * Module.finrank K D ≤
      Module.finrank K W + Module.finrank K L + r * Module.finrank K P := by
  have h := augmented_rank_bound μ ρ ε hε hexact hρ
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h
  rw [add_comm 1]
  simpa only [add_assoc] using h

end MagicPolynomials.FilteredRank

/-! ## FilteredPresentation -/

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

end MagicPolynomials.FilteredPresentation

/-! ## ShortWords -/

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
  LinearMap.pi (fun w : ShortWord α m => (Finsupp.lapply w.val).comp
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap)

theorem ker_shortCoefficients (m : ℕ) :
    LinearMap.ker (shortCoefficients (K:=K) (α:=α) m) = filtration m := by
  ext p
  rw [LinearMap.mem_ker, mem_filtration]
  change (fun w : ShortWord α m => p.coeff w.val) = 0 ↔ _
  exact ⟨fun h w hw => congrFun h ⟨w,hw⟩, fun h => funext (fun w => h w.val w.property)⟩

theorem finite_filtrationQuotient [Finite α] (m : ℕ) :
    FiniteDimensional K ((F K α) ⧸ (filtration (K:=K) (α:=α) m)) := by
  classical
  let : Fintype (ShortWord α m) := Fintype.ofFinite _
  let C := shortCoefficients (K:=K) (α:=α) m
  have hker : filtration m = LinearMap.ker C := (ker_shortCoefficients m).symm
  exact FiniteDimensional.of_injective ((filtration m).liftQ C hker.le)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hker))

/-- Any quotient of the stage `m` space is finite dimensional. -/
theorem finite_truncated_quotient [Finite α] (m : ℕ)
    (S : Submodule K (F K α)) (h : filtration m ≤ S) :
    FiniteDimensional K ((F K α) ⧸ S) := by
  let := finite_filtrationQuotient (K:=K) (α:=α) m
  exact FiniteDimensional.of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

/-- An upper bound on the length of surviving monomials forces the entire
corresponding homogeneous tail into the relation space. -/
theorem filtration_le_of_long_words (m : ℕ) (S : Submodule K (F K α))
    (h : ∀ w : FreeMonoid α, m ≤ w.length → MonoidAlgebra.single w (1 : K) ∈ S) :
    filtration m ≤ S := by
  intro p hp
  rw [← MonoidAlgebra.sum_coeff_single p]
  apply Submodule.sum_mem
  intro w hw
  have hl : m ≤ w.length := by
    by_contra! hlt
    exact Finsupp.mem_support_iff.mp hw (hp w hlt)
  have hs : (p.coeff w • MonoidAlgebra.single w (1 : K) : F K α) =
      MonoidAlgebra.single w (p.coeff w) := by rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [← hs]
  exact S.smul_mem (p.coeff w) (h w hl)

/-- Taking a further quotient cannot increase the dimension. -/
theorem quotient_finrank_anti {S T : Submodule K (F K α)}
    [FiniteDimensional K ((F K α) ⧸ S)] (h : S ≤ T) :
    Module.finrank K ((F K α) ⧸ T) ≤ Module.finrank K ((F K α) ⧸ S) := by
  have bound := (Submodule.factor h).finrank_range_le
  rwa [LinearMap.range_eq_top.mpr (Submodule.factor_surjective h), finrank_top] at bound

end
end WordDerivative

/-! ## TruncatedGrowth -/

/-! Glue between the concrete free algebra and the finite-dimensional growth
argument. Kernel control for the relator map is the remaining input. -/
namespace WordDerivative

noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

/-- The augmented last-letter map with its target cutoff as its index.
The zero-index version is unused by the positive-cutoff presentation. -/
def muAt (I : TwoSidedIdeal (F K (Fin r))) (m : ℕ) :
    K × (Fin r → Trunc I (m-1)) →ₗ[K] Trunc I m :=
  match m with
  | 0 => 0
  | m+1 => mu I m

theorem muAt_surj (I : TwoSidedIdeal (F K (Fin r))) (m : ℕ) (hm : 0 < m) :
    Function.Surjective (muAt I m) := by
  cases m with
  | zero => omega
  | succ m => exact mu_surj I m

instance finite_trunc (I : TwoSidedIdeal (F K (Fin r))) (m : ℕ) :
    FiniteDimensional K (Trunc I m) :=
  finite_truncated_quotient m (cutoff I m) le_sup_right

theorem finrank_trunc_zero (I : TwoSidedIdeal (F K (Fin r))) :
    Module.finrank K (Trunc I 0) = 0 := by
  change Module.finrank K ((F K (Fin r)) ⧸ cutoff I 0) = 0
  rw [cutoff_zero]
  exact Module.finrank_zero_of_subsingleton

/-- Once every last-letter dependency is covered by the relator columns,
the full quotient is infinite-dimensional if the presentation polynomial
is nonpositive at an interior point of the geometric interval. -/
theorem infinite_of_truncated_relators
    (I : TwoSidedIdeal (F K (Fin r))) (d n : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hpoly : 1-(r:ℝ)*t+t^d+(r:ℝ)*t^n ≤ 0)
    (ρ : ∀ m, (Trunc I (m-d) × (Fin r → Trunc I (m-n))) →ₗ[K]
      (K × (Fin r → Trunc I (m-1))))
    (hρ : ∀ m, 0 < m → LinearMap.ker (muAt I m) ≤ LinearMap.range (ρ m)) :
    ¬ FiniteDimensional K ((F K (Fin r)) ⧸ idealSub I) := by
  intro hfinite
  letI := hfinite
  apply MagicPolynomials.FilteredPresentation.unbounded_over_truncation
    (Trunc I) (finrank_trunc_zero I) r d n t ht0 ht1 hpoly (muAt I) ρ (muAt_surj I) hρ
  exact ⟨_, fun m => quotient_finrank_anti (show idealSub I ≤ cutoff I m from le_sup_left)⟩

end
end WordDerivative

/-! ## HigherVariableBridge -/

/-! Conversion of the exact higher-variable question to the monoid
algebra presentation used in the growth argument. -/
namespace MagicPolynomials

open WordDerivative
noncomputable section

variable (K : Type*) [Field K] {r : ℕ}

private abbrev e {K : Type*} [Field K] {r : ℕ} :
    FreeAlgebra K (Fin r) ≃ₐ[K] F K (Fin r) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

@[simp] theorem equiv_generator (i : Fin r) :
    e (FreeAlgebra.ι K i) = letter i := by
  unfold e FreeAlgebra.equivMonoidAlgebraFreeMonoid
  rw [AlgEquiv.ofAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

@[simp] theorem equiv_word (w : List (Fin r)) :
    e (word K r w) = MonoidAlgebra.single (FreeMonoid.ofList w) 1 := by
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


end
end MagicPolynomials

/-- The explicit higher-variable existence question has a negative answer. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393302.main) := by
  rintro ⟨K, k, hk⟩
  exact @MagicPolynomials.no_higherVariableExists K k hk
