import Sharp
import Envelope

noncomputable section
open scoped Classical
open Finset
namespace Deletion

variable {ε : ℝ}

theorem tune_small {m : ℕ} (hm : 0 < m) (he : 0 < ε) (e : ε ≤ cutoff m) :
    ∃ a t : ℝ, 0 ≤ a ∧ Step m t ∧ 1 ≤ t ∧
      t*(m+1-t)*ε ≤ m*(t-1)*a ∧ a+t = edge m ε := by
  let r := 1-ε/m
  let s := Real.sqrt ε / Real.sqrt r
  have p : 0 < (m:ℝ) := by positivity
  rw [cutoff,le_div_iff₀ (by positivity)] at e
  have k : ε < m := lt_of_mul_lt_mul_right (a:=(m:ℝ)) (by nlinarith) p.le
  have hr : 0 < r := sub_pos.mpr ((div_lt_one p).mpr k)
  have hs : 0 < s := by unfold s; positivity
  have d : r*s^2 = ε := by
    unfold s
    rw [div_pow,Real.sq_sqrt he.le,Real.sq_sqrt hr.le,mul_div_cancel₀ _ hr.ne']
  have u : ε ≤ r*(m:ℝ)^2 := by
    unfold r
    rw [sub_mul,div_mul_eq_mul_div,show ε*(m:ℝ)^2/m=ε*m by field_simp]
    linarith
  have w : s ≤ m := by nlinarith only [p,le_of_mul_le_mul_left (d.le.trans u) hr]
  have v : s*Real.sqrt r = Real.sqrt ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨(1+s)*((m:ℝ)-s)*r*s/m,1+s,div_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr w)) hr.le) hs.le) p.le,
    ⟨hm,by positivity,by linarith⟩,by linarith,le_of_eq ?_,?_⟩
  · rw [← d]
    field_simp
    ring
  change _ = (Real.sqrt r + Real.sqrt ε)^2
  rw [← v,← one_add_mul, mul_pow,Real.sq_sqrt hr.le]
  have g : r*s^2/m = 1-r := by rw [d]; unfold r; ring
  rw [show (1+s)*((m:ℝ)-s)*r*s/m = (1+s)*(r*s-r*s^2/m) by field_simp,g]
  ring

theorem tune {m : ℕ} (hm : 0 < m) (he : 0 < ε) :
    ∃ a t : ℝ, 0 ≤ a ∧ Step m t ∧ 1 ≤ t ∧
      t*(m+1-t)*ε ≤ m*(t-1)*a ∧ a+t = edge m (min ε (cutoff m)) := by
  rcases le_total ε (cutoff m) with e|e
  · rw [min_eq_left e]
    exact tune_small hm he e
  rw [min_eq_right e,edge_cutoff (by positivity)]
  exact ⟨0,m+1,le_rfl,⟨hm,by positivity,le_rfl⟩,by simp,by simp,by simp⟩

end Deletion

#print axioms Deletion.tune_small
#print axioms Deletion.tune
