import RealSlope

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}

theorem Negative.coefficients (n : Negative p) (e : 0 < (p.eval 0).re) :
    ∀ i : ℕ, 0 ≤ (p.coeff i).re := by
  revert e
  refine n.recurse (P:=fun p => 0 < (p.eval 0).re → ∀ i, 0 ≤ (p.coeff i).re) ?_ ?_
  · intro a _ h i
    rw [eval_C] at h
    by_cases k : i = 0
    · simpa [k] using h.le
    simp [coeff_C,k]
  intro r hr q _ ih h i
  simp only [eval_mul,eval_sub,eval_X,eval_C,zero_sub,neg_mul,Complex.neg_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  have t : 0 < (q.eval 0).re := by
    by_contra! u
    linarith [mul_nonneg_of_nonpos_of_nonpos hr.le u]
  rw [sub_mul,coeff_sub,coeff_C_mul,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have g : 0 ≤ ((X*q).coeff i).re := by
    cases i with
    | zero => simp
    | succ j => rw [coeff_X_mul]; exact ih t j
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hr.le (ih t i)).trans g)

/-- Inverting one factor is a finite triangular recurrence on the coefficients. -/
theorem undo_derivative (n : Negative (p-derivative p)) (e : 0 < ((p-derivative p).eval 0).re) :
    0 < (p.eval 0).re := by
  have d (i : ℕ) :
      (p.coeff (i+1)).re * (i+1) ≤ (p.coeff i).re := by
    have b := n.coefficients e i
    simp only [coeff_sub,coeff_derivative,Complex.sub_re,Complex.mul_re,
      Complex.add_re,Complex.add_im,Complex.natCast_re,Complex.natCast_im,
      Complex.one_re,Complex.one_im,add_zero,mul_zero,sub_zero] at b
    exact sub_nonneg.mp b
  have h (i : ℕ) : 0 ≤ (p.coeff i).re := by
    by_contra! x
    have k (m : ℕ) : (p.coeff (i+m)).re < 0 := by
      induction m with
      | zero => exact x
      | succ m ih =>
        by_contra! z
        exact (not_le_of_gt ih) ((mul_nonneg z (by positivity)).trans (d (i+m)))
    have b := k (p.natDegree+1)
    rw [coeff_eq_zero_of_natDegree_lt (by omega),Complex.zero_re] at b
    exact lt_irrefl _ b
  rw [eval_sub,Complex.sub_re,← coeff_zero_eq_eval_zero (p:=derivative p),coeff_derivative] at e
  simp only [Nat.cast_zero,zero_add,mul_one] at e
  linarith [h 1]

end Deletion

#print axioms Deletion.Negative.coefficients
#print axioms Deletion.undo_derivative
