import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

open scoped BigOperators

namespace MagicIndependence

variable (K : Type*) [Field K]

abbrev V (n : ℕ) := Fin n × Fin n → K

noncomputable def basis (n : ℕ) := Pi.basisFun K (Fin n × Fin n)

noncomputable def e (n i j : ℕ) : V K n :=
  if hi : i<n then if hj : j<n then basis K n (⟨i,hi⟩,⟨j,hj⟩) else 0 else 0

theorem e_fin (n : ℕ) (i j : Fin n) :
    e K n i.val j.val = basis K n (i,j) := by simp [e, i.isLt, j.isLt]

noncomputable def shift (n : ℕ) : Module.End K (V K n) :=
  (basis K n).constr K fun u => e K n (u.1.val+1) u.2.val

theorem shift_e (n i j : ℕ) : shift K n (e K n i j)=e K n (i+1) j := by
  by_cases hi : i<n
  · by_cases hj : j<n
    · rw [show e K n i j = basis K n (⟨i,hi⟩,⟨j,hj⟩) by simp [e,hi,hj]]
      unfold shift
      exact Basis.constr_basis _ K _ _
    · simp [e,hj]
  · simp [e,hi,show ¬i+1<n by omega]

theorem e_coord (n i j : ℕ) (u : Fin n × Fin n) :
    e K n i j u = if i = u.1.val ∧ j = u.2.val then 1 else 0 := by
  by_cases hi : i<n
  · by_cases hj : j<n
    · simp only [e, dif_pos hi, dif_pos hj, basis, Pi.basisFun_apply, Pi.single_apply]
      congr 1
      apply propext
      constructor
      · intro h
        exact ⟨(congrArg (fun z : Fin n × Fin n => z.1.val) h).symm,
          (congrArg (fun z : Fin n × Fin n => z.2.val) h).symm⟩
      · intro h
        exact Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm)
    · simp [e,hj,show j ≠ u.2.val by omega]
  · simp [e,hi,show i ≠ u.1.val by omega]

theorem decomp (n : ℕ) (v : V K n) :
    ∑ u : Fin n × Fin n, v u • basis K n u = v := by
  funext u
  simp [basis, Pi.basisFun_apply, Pi.single_apply, mul_ite, Finset.sum_apply]

theorem end_coord (n : ℕ) (T : Module.End K (V K n)) (v : V K n) (u : Fin n × Fin n) :
    T v u = ∑ w : Fin n × Fin n, v w * T (basis K n w) u := by
  calc
    _ = T (∑ w : Fin n × Fin n, v w • basis K n w) u := by rw [decomp]
    _ = _ := by simp [Finset.sum_apply]

theorem shift_low (n d : ℕ) (v : V K n) (hv : ∀ u : Fin n × Fin n, u.1.val<d → v u=0)
    (u : Fin n × Fin n) (hu : u.1.val<d+1) : shift K n v u = 0 := by
  rw [end_coord]
  apply Finset.sum_eq_zero
  intro w _
  rw [← e_fin, shift_e, e_coord]
  by_cases he : w.1.val+1=u.1.val ∧ w.2.val=u.2.val
  · rw [if_pos he,hv w (by have := he.1; omega),zero_mul]
  · rw [if_neg he,mul_zero]

noncomputable def xOn (n : ℕ) (a b : K) : ℕ → ℕ → V K n
  | 0, j => e K n 0 (j+1)
  | i+1, j => a • e K n (i+2) j + b • shift K n (shift K n (xOn n a b i j))

theorem xOn_low (n : ℕ) (a b : K) (i j : ℕ) (hi : 0 < i)
    (u : Fin n × Fin n) (hu : u.1.val < i+1) : xOn K n a b i j u = 0 := by
  induction i generalizing u with
  | zero => omega
  | succ i ih =>
      have hs : shift K n (shift K n (xOn K n a b i j)) u = 0 := by
        refine shift_low K n (i+1) _ (fun v hv => ?_) u (by omega)
        refine shift_low K n i _ (fun w hw => ?_) v hv
        exact ih (by omega) w (by omega)
      simp [xOn, hs,e_coord, show i+2 ≠ u.1.val by omega]

theorem xOn_outside (n : ℕ) (a b : K) (i j : ℕ) (h : n ≤ i ∨ n ≤ j) :
    xOn K n a b i j = 0 := by
  rcases h with hi | hj
  · funext u
    exact xOn_low K n a b i j (by have := u.1.isLt; omega) u (by have := u.1.isLt; omega)
  · induction i with
    | zero => simp [xOn, e, show ¬j+1<n by omega]
    | succ i ih => simp [xOn, ih, e, show ¬j<n by omega]

noncomputable def x (n : ℕ) (a b : K) : Module.End K (V K n) :=
  (basis K n).constr K (fun u => xOn K n a b u.1.val u.2.val)

theorem x_e (n : ℕ) (a b : K) (i j : ℕ) :
    x K n a b (e K n i j)=xOn K n a b i j := by
  by_cases hi : i<n
  · by_cases hj : j<n
    · rw [show e K n i j = basis K n (⟨i,hi⟩,⟨j,hj⟩) by simp [e,hi,hj]]
      unfold x
      exact Basis.constr_basis _ K _ _
    · simp [e,hj,xOn_outside K n a b i j (Or.inr (by omega))]
  · simp [e,hi,xOn_outside K n a b i j (Or.inl (by omega))]

theorem relation (n : ℕ) (a b : K) :
    x K n a b * shift K n = a • (shift K n)^2 + b • ((shift K n)^2 * x K n a b) := by
  apply (basis K n).ext
  rintro ⟨i,j⟩
  rw [← e_fin]
  change x K n a b (shift K n (e K n i.val j.val)) =
    a • shift K n (shift K n (e K n i.val j.val)) +
    b • shift K n (shift K n (x K n a b (e K n i.val j.val)))
  simp only [shift_e,x_e,xOn]

def level {n : ℕ} (u : Fin n × Fin n) : ℕ := if u.1.val = 0 then u.2.val else u.1.val

theorem x_low (n : ℕ) (a b : K) (p q : Fin n × Fin n) (h : level q ≤ level p) :
    x K n a b (basis K n p) q = 0 := by
  rw [← e_fin K n p.1 p.2,x_e]
  by_cases hp : p.1.val = 0
  · rw [hp,xOn,e_coord]
    split
    · rename_i hh
      simp [level,hp,← hh.1,← hh.2] at h
    · rfl
  · apply xOn_low K n a b _ _ (by omega)
    have hq : q.1.val=0 ∨ q.1.val≤p.1.val := by
      by_cases hzero : q.1.val=0
      · exact Or.inl hzero
      · exact Or.inr (by simpa [level,hp,hzero] using h)
    omega

theorem x_grading (n : ℕ) (a b : K) (v : V K n) (d : ℕ)
    (hv : ∀ q : Fin n × Fin n, level q<d → v q=0)
    (q : Fin n × Fin n) (hq : level q<d+1) : x K n a b v q = 0 := by
  rw [end_coord]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : level p<d
  · rw [hv p hp, zero_mul]
  · rw [x_low K n a b p q (by omega),mul_zero]

theorem x_nilpotent (n : ℕ) (a b : K) : (x K n a b)^n = 0 := by
  have h (d : ℕ) (v : V K n) (q : Fin n × Fin n) (hq : level q<d) :
      ((x K n a b)^d) v q = 0 := by
    induction d generalizing q with
    | zero => omega
    | succ d ih =>
        rw [pow_succ']
        exact x_grading K n a b _ d ih q hq
  apply LinearMap.ext
  intro v
  funext q
  exact h n v q (by unfold level; split <;> apply Fin.isLt)

theorem shift_pow_e (n i j d : ℕ) : ((shift K n)^d) (e K n i j)=e K n (i+d) j := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [pow_succ']
      change shift K n (((shift K n)^d) (e K n i j))=_
      rw [ih,shift_e]
      rfl

theorem shift_nilpotent (n : ℕ) : (shift K n)^n = 0 := by
  apply (basis K n).ext
  rintro ⟨i,j⟩
  rw [← e_fin,shift_pow_e]
  simp [e,show ¬i.val+n<n by omega]

theorem x_pow_e_zero (n : ℕ) (a b : K) (j d : ℕ) :
    ((x K n a b)^d) (e K n 0 j)=e K n 0 (j+d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [pow_succ']
      change x K n a b (((x K n a b)^d) (e K n 0 j))=_
      rw [ih, x_e]
      rfl

theorem evaluates_to_basis (n : ℕ) (a b : K) (i j : Fin n) :
    (((shift K n)^i.val) * ((x K n a b)^j.val)) (e K n 0 0) = basis K n (i,j) := by
  change ((shift K n)^i.val) (((x K n a b)^j.val) (e K n 0 0)) = _
  rw [x_pow_e_zero,shift_pow_e]
  simpa using e_fin K n i j

end MagicIndependence
