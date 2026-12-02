import MagicSpan

namespace MagicPolynomials

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private theorem pure_left (u v : A) (huv : u*v=0) (c d : K) (n : ℕ) :
    u*(c • u + d • v)^n = c^n • u^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hzero : u^(n+1)*v = 0 := by
        rw [pow_succ,mul_assoc,huv,mul_zero]
      rw [pow_succ,← mul_assoc,ih,Algebra.smul_mul_assoc,mul_add,Algebra.mul_smul_comm,
        Algebra.mul_smul_comm,hzero,smul_zero,add_zero,smul_smul, ← pow_succ, ← pow_succ]

private theorem pure_right (u v : A) (huv : u*v=0) (c d : K) (n : ℕ) :
    (c • u + d • v)^n*v = d^n • v^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hzero : u*v^(n+1) = 0 := by
        rw [pow_succ',← mul_assoc,huv,zero_mul]
      rw [pow_succ',mul_assoc,ih,Algebra.mul_smul_comm,add_mul,Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc,hzero,smul_zero,zero_add,smul_smul, ← pow_succ, ← pow_succ']

/-- For two independent homogeneous linear factors, the relation u v = 0 makes
the positive-degree part nilpotent after imposing common powers of any two
independent linear combinations of those factors. -/
theorem factorized_magic (u v : A) (huv : u*v=0) (a b c d : K)
    (ha : a ≠ 0 ∨ c ≠ 0) (hb : b ≠ 0 ∨ d ≠ 0) (n : ℕ)
    (hx : (a • u+b • v)^n=0) (hy : (c • u+d • v)^n=0) (w : List Bool)
    (hlen : 2*n+1 ≤ w.length) :
    evaluate (a • u+b • v) (c • u+d • v) w = 0 := by
  have hleft {e f : K} (he : e ≠ 0) (h : (e • u + f • v)^n=0) :
      u^(n+1)=0 := by
    have h' := pure_left u v huv e f n
    rw [h,mul_zero] at h'
    rcases smul_eq_zero.mp h'.symm with hz | hz
    · exact False.elim ((pow_ne_zero _ he) hz)
    · exact hz
  have hright {e f : K} (hf : f ≠ 0) (h : (e • u + f • v)^n=0) :
      v^(n+1)=0 := by
    have h' := pure_right u v huv e f n
    rw [h,zero_mul] at h'
    rcases smul_eq_zero.mp h'.symm with hz | hz
    · exact False.elim ((pow_ne_zero _ hf) hz)
    · exact hz
  have hun : u^(n+1)=0 := ha.elim (fun he => hleft he hx) (fun he => hleft he hy)
  have hvn : v^(n+1)=0 := hb.elim (fun he => hright he hx) (fun he => hright he hy)
  have hrel : u*v = (0:K) • v^2 + (0:K) • (v^2*u) := by simpa using huv
  have hstep (e f : K) {z : A} {k : ℕ} (hz : z ∈ normal (K:=K) u v k) :
      (e • u + f • v)*z ∈ normal (K:=K) u v (k+1) := by
    rw [add_mul,Algebra.smul_mul_assoc,Algebra.smul_mul_assoc]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (shift_x (K:=K) 0 0 hrel hz)
    · exact Submodule.smul_mem _ _ (by simpa using shift_y (K:=K) hz 1)
  have hmem : evaluate (a • u+b • v) (c • u+d • v) w ∈ normal (K:=K) u v w.length := by
    clear hlen
    induction w with
    | nil => simpa [evaluate] using monomial (K:=K) u v 0 0 (d:=0) (by decide)
    | cons z w ih =>
        cases z
        · simpa [evaluate] using hstep a b ih
        · simpa [evaluate] using hstep c d ih
  have zeroOfMem : normal (K:=K) u v (2*n+1) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro z ⟨i,j,hij,rfl⟩
    change v^i*u^j=0
    have vanishing {z : A} {m l : ℕ} (h : z^m=0) (hml : m ≤ l) : z^l=0 := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hml
      rw [pow_add,h,zero_mul]
    by_cases h : n+1 ≤ i
    · rw [vanishing hvn h,zero_mul]
    · rw [vanishing hun (by omega),mul_zero]
  exact zeroOfMem (mono_normal hlen hmem)

#print axioms factorized_magic

end MagicPolynomials
