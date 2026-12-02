import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic

namespace MagicPolynomials

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- If x and y are nilpotent, a left linear factor with constant term 1
does not change the relation xy = 0. -/
theorem remove_left_factor (x y : A) (a b : K) (n m : ℕ)
    (hx : x^n=0) (hy : y^m=0)
    (h : x*y = (a • x + b • y)*(x*y)) : x*y=0 := by
  let z := x*y
  have hz : z=(a • x + b • y)*z := h
  have step : x*z = a • (x*(x*z)) + b • (z*z) := by
    have hh := congrArg (x * ·) hz
    simpa only [mul_add,add_mul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,mul_assoc,z]
      using hh
  have vanish_x (v : A) (hv : x*v = a • (x*(x*v))) : x*v=0 := by
    have ht (k : ℕ) : x*v = a^k • (x^(k+1)*v) := by
      induction k with
      | zero => simp
      | succ k ih =>
          calc
            _ = a^k • (x^k*(x*v)) := by simpa only [pow_succ, mul_assoc] using ih
            _ = a^k • (x^k*(a • (x*(x*v)))) := congrArg (fun t => a^k • (x^k*t)) hv
            _ = _ := by
              rw [Algebra.mul_smul_comm,smul_smul,← pow_succ]
              simp only [pow_succ, mul_assoc]
    simpa [pow_succ,hx] using ht n
  by_cases hb : b=0
  · have hv : x*z = a • (x*(x*z)) := by simpa [hb] using step
    have h0 := vanish_x z hv
    simpa only [hb,zero_smul,add_zero,Algebra.smul_mul_assoc,h0,smul_zero] using hz
  · let T := x - a • x^2
    have hT : T*z = b • (z*z) := by
      dsimp [T]
      rw [sub_mul,Algebra.smul_mul_assoc,pow_two,mul_assoc]
      nth_rw 1 [step]
      exact add_sub_cancel_left _ _
    have Tnil : T^n=0 := by
      have hfactor : T = x*(1-a • x) := by
        simp [T,mul_sub,Algebra.mul_smul_comm,pow_two]
      have hcomm : Commute x (1-a • x) := by
        exact (Commute.one_right x).sub_right ((Commute.refl x).smul_right a)
      rw [hfactor,hcomm.mul_pow,hx,zero_mul]
    have powers (k : ℕ) : T^k*z = b^k • z^(k+1) := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ',mul_assoc,ih,Algebra.mul_smul_comm]
          have hmul : T*z^(k+1) = b • z^(k+2) := by
            rw [pow_succ',← mul_assoc,hT,Algebra.smul_mul_assoc, mul_assoc]
            simp only [pow_succ',mul_assoc]
          rw [hmul,smul_smul,← pow_succ]
    have htop : z^(n+1)=0 := by
      have h' := powers n
      rw [Tnil,zero_mul] at h'
      exact (smul_eq_zero.mp h'.symm).resolve_left (pow_ne_zero _ hb)
    have descend (j : ℕ) (hj : z^(j+2)=0) : z^(j+1)=0 := by
      have vT : T*z^(j+1)=0 := by
        rw [pow_succ',← mul_assoc,hT,Algebra.smul_mul_assoc,mul_assoc]
        rw [← pow_succ',← pow_succ',hj,smul_zero]
      have hv : x*z^(j+1) = a • (x*(x*z^(j+1))) := by
        simpa [T,sub_mul,Algebra.smul_mul_assoc,pow_two,mul_assoc,sub_eq_zero] using vT
      have hzero := vanish_x (z^(j+1)) hv
      have hy' : z^(j+1) = b • (y*z^(j+1)) := by
        have ht := congrArg (· * z^j) hz
        change z*z^j = ((a • x + b • y)*z)*z^j at ht
        simp only [add_mul, Algebra.smul_mul_assoc, mul_assoc, ← pow_succ'] at ht
        rw [hzero,smul_zero,zero_add] at ht
        exact ht
      have iter (k : ℕ) : z^(j+1) = b^k • (y^k*z^(j+1)) := by
        induction k with
        | zero => simp
        | succ k ih =>
            calc
              _ = b^k • (y^k*z^(j+1)) := ih
              _ = b^k • (y^k*(b • (y*z^(j+1)))) := congrArg (fun v => b^k • (y^k*v)) hy'
              _ = _ := by rw [Algebra.mul_smul_comm,smul_smul,← pow_succ,← mul_assoc,← pow_succ]
      simpa [hy] using iter m
    have all (k : ℕ) (hh : z^(k+1)=0) : z=0 := by
      induction k with
      | zero => simpa using hh
      | succ k ih => exact ih (descend k hh)
    exact all n htop

#print axioms remove_left_factor

end MagicPolynomials
