import WordDerivative
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.RingTheory.TwoSidedIdeal.Operations

namespace WordDerivative
open scoped BigOperators
noncomputable section

variable {K α : Type*} [Field K]

def filtration (m : ℕ) : Submodule K (F K α) where
  carrier := {p | ∀ w : FreeMonoid α, w.length < m → p w = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq w hw
    change p w + q w = 0
    rw [hp w hw, hq w hw, add_zero]
  smul_mem' := by
    intro c p hp w hw
    change c * p w = 0
    rw [hp w hw, mul_zero]

theorem mem_filtration {m : ℕ} {p : F K α} :
    p ∈ filtration m ↔ ∀ w : FreeMonoid α, w.length < m → p w = 0 := Iff.rfl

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
  have hmem : w ∈ (p*q).support := Finsupp.mem_support_iff.mpr hn
  obtain ⟨u,hu,v,hv,he⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_mul p q hmem)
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
  apply Finsupp.single_eq_of_ne
  intro h
  rw [← h] at hw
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
