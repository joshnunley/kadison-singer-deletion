import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}

/-- The logarithmic derivative of a complex polynomial on a line. -/
def slope (p : ℂ[X]) (z : ℂ) := (derivative p).eval z / p.eval z

theorem reciprocal_lower {w : ℂ} (h : w.im < 0) : (1 / ((0:ℂ) - w)).im < 0 := by
  have n : (0:ℂ) - w ≠ 0 := by
    intro q
    simp at q
    simp [q] at h
  rw [one_div,Complex.inv_im]
  apply div_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr n)
  simp [h]

theorem sum_lower (s : Multiset ℂ) (h : ∀ w ∈ s, w.im < 0) :
    let z := (s.map fun w => 1/((0:ℂ)-w)).sum
    z = 0 ∨ z.im < 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have e := ih (fun w u => h w (Multiset.mem_cons_of_mem u))
    have n := reciprocal_lower (h a (Multiset.mem_cons_self _ _))
    simp only [Multiset.map_cons,Multiset.sum_cons,Complex.add_im]
    right
    rcases e with z|z
    · rw [z,Complex.zero_im,add_zero]; exact n
    exact add_neg n z

theorem slope_lower (h : ∀ z : ℂ, 0 ≤ z.im → p.eval z ≠ 0) :
    slope p 0 = 0 ∨ (slope p 0).im < 0 := by
  have b := h 0 (by simp)
  have nz : p ≠ 0 := by rintro rfl; simp at b
  rw [slope,(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero b]
  apply sum_lower
  intro w t
  exact lt_of_not_ge fun l => h w l ((mem_roots nz).mp t)

theorem sum_estimate (s : Multiset ℂ) (d : ℝ) (hd : 0 < d)
    (h : ∀ w ∈ s, d ≤ -w.im) :
    d * ‖(s.map fun w => 1/((0:ℂ)-w)).sum‖ ≤ (s.card : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have e := ih (fun w u => h w (Multiset.mem_cons_of_mem u))
    have b : d ≤ ‖(0:ℂ)-a‖ := (h a (Multiset.mem_cons_self _ _)).trans
      (by simpa using (neg_le_abs a.im).trans (Complex.abs_im_le_norm a))
    have n : d * ‖1 / ((0:ℂ)-a)‖ ≤ 1 := by
      rw [norm_div,norm_one,← mul_div_assoc,mul_one,div_le_one (hd.trans_le b)]
      exact b
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd.le).trans ?_
    rw [mul_add,add_comm]
    exact add_le_add e n

theorem slope_bound {d : ℝ} (hd : 0 < d) (h : ∀ z : ℂ, -z.im < d → p.eval z ≠ 0) :
    d * ‖slope p 0‖ ≤ p.natDegree := by
  have b := h 0 (by simpa using hd)
  have nz : p ≠ 0 := by rintro rfl; simp at b
  rw [slope,(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero b,
    (IsAlgClosed.splits p).natDegree_eq_card_roots]
  exact sum_estimate _ _ hd (fun w t => le_of_not_gt fun l => h w l ((mem_roots nz).mp t))

end Deletion

#print axioms Deletion.reciprocal_lower
#print axioms Deletion.sum_lower
#print axioms Deletion.slope_lower
#print axioms Deletion.sum_estimate
#print axioms Deletion.slope_bound
