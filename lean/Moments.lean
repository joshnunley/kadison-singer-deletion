import Simplex

noncomputable section
open scoped Classical
open Finset
namespace Deletion

variable {M : Type} [Fintype M] [Nonempty M]

def proj (w : Option M) (x : M → ℝ) := ∑ j, direction w j * x j

theorem proj_sum (x : M → ℝ) : ∑ w, proj w x = 0 := by
  unfold proj
  rw [sum_comm]
  simp only [← Finset.sum_mul,centered,zero_mul,sum_const_zero]

theorem entry_cov (x : M → ℝ) (j : M) :
    ∑ w, direction w j * proj w x = (Fintype.card (Option M) : ℝ) * (x j / Fintype.card M) := by
  simp only [proj,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,covariance]
  rw [Finset.sum_eq_single j]
  · simp [unitEntry]; ring
  · intro i _ d; simp [unitEntry,d.symm]
  simp

theorem proj_cov (x y : M → ℝ) :
    ∑ w, proj w x * proj w y =
      (Fintype.card (Option M) : ℝ) * ((∑ j, x j * y j) / Fintype.card M) := by
  simp only [show ∀ w, proj w x = ∑ j, x j * direction w j by intro w; simp [proj,mul_comm],
    sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,entry_cov,Finset.sum_div]
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem affine_cov (a b c : ℝ) (x y : M → ℝ) :
    (Fintype.card (Option M) : ℝ)⁻¹ *
      (∑ w, (a+b*proj w x)*(c+b*proj w y)) =
        a*c + b^2/(Fintype.card M : ℝ) * ∑ j, x j * y j := by
  have h (w) : (a+b*proj w x)*(c+b*proj w y) =
      a*c + a*b*proj w y + c*b*proj w x + b^2 * (proj w x * proj w y) := by ring
  simp only [h,sum_add_distrib,← mul_sum,proj_sum,proj_cov,sum_const,card_univ,nsmul_eq_mul]
  have p : (Fintype.card (Option M):ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Deletion

#print axioms Deletion.proj_sum
#print axioms Deletion.entry_cov
#print axioms Deletion.proj_cov
#print axioms Deletion.affine_cov
