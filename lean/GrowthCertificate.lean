import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rational evaluations of the filtered Golod--Shafarevich polynomials.
The dimension theorem that uses these evaluations is an external theorem. -/
namespace MagicPolynomials

theorem three_or_more (r n : ℕ) (hr : 3 ≤ r) (hn : 4 ≤ n) (degree : ℕ)
    (hd : 2 ≤ degree) :
    1 - (r : ℚ) * (1/2) + (1/2 : ℚ)^degree + (r : ℚ) * (1/2 : ℚ)^n < 0 := by
  have hdegree : (1/2 : ℚ)^degree ≤ (1/2 : ℚ)^2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  have hn' : (1/2 : ℚ)^n ≤ (1/2 : ℚ)^4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hr' : (3 : ℚ) ≤ r := by exact_mod_cast hr
  have hg : (r : ℚ) * (1/2 : ℚ)^n ≤ (r : ℚ) * (1/2 : ℚ)^4 :=
    mul_le_mul_of_nonneg_left hn' (by positivity)
  norm_num at hdegree hg
  calc
    _ ≤ 1 - (r : ℚ) * (1/2) + 1/4 + (r : ℚ) * (1/16) :=
      add_le_add (add_le_add_left hdegree _) hg
    _ = (20 - 7 * (r : ℚ))/16 := by ring
    _ = (20 - 7 * (r : ℚ)) * (1/16) := by ring
    _ < 0 := mul_neg_of_neg_of_pos (by linarith only [hr']) (by norm_num)

theorem two_with_no_quadratic (n : ℕ) (hn : 10 ≤ n) (degree : ℕ)
    (hd : 3 ≤ degree) :
    1 - 2 * (2/3 : ℚ) + (2/3 : ℚ)^degree + 2 * (2/3 : ℚ)^n < 0 := by
  have hdegree : (2/3 : ℚ)^degree ≤ (2/3 : ℚ)^3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  have hn' : (2/3 : ℚ)^n ≤ (2/3 : ℚ)^10 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  norm_num at *
  linarith only [hdegree,hn']

#print axioms MagicPolynomials.three_or_more
#print axioms MagicPolynomials.two_with_no_quadratic
end MagicPolynomials
