import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic

namespace MagicPolynomials

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private theorem zero_of_scalar {c : K} {w : A} (hc : c ≠ 0) (h : c • w=0) : w=0 :=
  (smul_eq_zero.mp h).resolve_left hc

/-- In exponent two, any nonzero alternating term of degree two or three
forces both alternating cubes to vanish. -/
theorem exponentTwo (x y : A) (b c e g : K) (hx : x*x=0) (hy : y*y=0)
    (hr : b • (x*y) + c • (y*x) + e • (x*y*x) + g • (y*x*y) = 0)
    (h : b≠0 ∨ c≠0 ∨ e≠0 ∨ g≠0) :
    (x*y)^3=0 ∧ (y*x)^3=0 := by
  have hxx (w : A) : x*(x*w)=0 := by rw [← mul_assoc,hx,zero_mul]
  have hyy (w : A) : y*(y*w)=0 := by rw [← mul_assoc,hy,zero_mul]
  have hswap : (x*y)^2=0 ∨ (y*x)^2=0 := by
    by_cases hb : b=0
    · by_cases hc : c=0
      · by_cases he : e=0
        · have hg : g≠0 := by simpa [hb,hc,he] using h
          have hh := congrArg (x * ·) hr
          change x*(b • (x*y) + c • (y*x) + e • (x*y*x) + g • (y*x*y)) = x*0 at hh
          simp only [hb,hc,he,zero_smul,zero_add,mul_zero,Algebra.mul_smul_comm,mul_assoc] at hh
          refine Or.inl (zero_of_scalar hg ?_)
          simpa only [pow_two,mul_assoc,smul_zero,add_zero] using hh
        · have hh := congrArg (y * ·) hr
          change y*(b • (x*y) + c • (y*x) + e • (x*y*x) + g • (y*x*y)) = y*0 at hh
          simp only [hb,hc,zero_smul,zero_add,mul_zero,mul_add,Algebra.mul_smul_comm,mul_assoc,
            hyy,add_zero] at hh
          refine Or.inr (zero_of_scalar he ?_)
          simpa only [pow_two,mul_assoc,smul_zero,add_zero] using hh
      · have hh := congrArg (fun w => x*w*y) hr
        change x*(b • (x*y) + c • (y*x) + e • (x*y*x) + g • (y*x*y))*y=x*0*y at hh
        simp only [hb,zero_smul,zero_add,mul_zero,zero_mul,mul_add,add_mul,Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc,mul_assoc,hxx,hy,hyy,add_zero] at hh
        refine Or.inl (zero_of_scalar hc ?_)
        simpa only [pow_two,mul_assoc,smul_zero,add_zero] using hh
    · have hh := congrArg (fun w => y*w*x) hr
      change y*(b • (x*y) + c • (y*x) + e • (x*y*x) + g • (y*x*y))*x=y*0*x at hh
      simp only [mul_zero,zero_mul,mul_add,add_mul,Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc,mul_assoc,hxx,hx,hyy,add_zero] at hh
      refine Or.inr (zero_of_scalar hb ?_)
      simpa only [pow_two,mul_assoc,smul_zero,add_zero] using hh
  have cross (u v : A) (hh : (u*v)^2=0) : (v*u)^3=0 := by
    have ht : (v*u)^3 = v*((u*v)^2)*u := by noncomm_ring
    rw [ht,hh,mul_zero,zero_mul]
  rcases hswap with hh | hh
  · exact ⟨by rw [show (3:ℕ) = 2+1 by decide,pow_add,hh,zero_mul],cross x y hh⟩
  · exact ⟨cross y x hh,by rw [show (3:ℕ) = 2+1 by decide,pow_add,hh,zero_mul]⟩

#print axioms exponentTwo

end MagicPolynomials
