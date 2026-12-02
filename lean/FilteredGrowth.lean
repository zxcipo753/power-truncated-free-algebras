import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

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

#print axioms three_generators
#print axioms two_generators_no_quadratic
end MagicPolynomials.FilteredGrowth
