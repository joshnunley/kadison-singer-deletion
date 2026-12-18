import Tangent

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}
variable {n : ℕ} {l c : Fin n → ℝ}
variable {m k : ℕ} {α : ℝ}

theorem margin {x : ℝ} (hx : 0 ≤ x) (ht : 0 < t)
    (b : α - x/(1+t*x) ≤ 1-1/t) :
    1/(t*(1+t*x)) ≤ 1-α := by
  rw [show 1/(t*(1+t*x)) = 1/t-x/(1+t*x) by field_simp; ring]
  linarith

theorem Breakdown.safe_rank (b : Breakdown p q l c)
    (hm : 0 < m) (ht : 0 < t) (s : t ≤ m+1)
    (e : Fee m t (rate p 0)) (h : (active l).card ≤ m+1) : 0 < 1-rate p t := by
  rcases (active l).eq_empty_or_nonempty with g|⟨i,hi⟩
  · simp [b.on_active ht.le,g]
  have hx := b.pos_of_mem i hi
  exact lt_of_lt_of_le (by positivity) (margin hx.le ht (b.after_deletion hm ht s e h i hi))

theorem rank_scalar {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t)
    (k : 1/(t*(1+t*x)) ≤ 1-α) :
    y/(1+t*x) + y*x/(1+t*x)^2/(1-α) ≤ y := by
  have u : 0 < 1/(t*(1+t*x)) := by positivity
  refine (add_le_add_right (div_le_div_of_nonneg_left (by positivity) u k) _).trans_eq ?_
  field_simp

theorem Breakdown.control_rank (b : Breakdown p q l c) (d : Negative p)
    (hm : 0 < m) (ht : 0 < t) (s : t ≤ m+1)
    (e : Fee m t (rate p 0)) (h : (active l).card ≤ m+1) :
    (readAt q t/readAt p t).re ≤ score p q 0 := by
  rw [loss_ratio d ht.le (b.safe_rank hm ht s e h),b.value t ht.le,b.drop t ht.le,
    b.totals.2,Finset.sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hx : l i = 0
  · simp [hx]
  have hi : i ∈ active l := mem_filter.mpr (And.intro (mem_univ i) hx)
  exact rank_scalar (b.pos i) (b.weights i) ht
    (margin (b.pos i) ht (b.after_deletion hm ht s e h _ hi))

end Deletion

#print axioms Deletion.margin
#print axioms Deletion.Breakdown.safe_rank
#print axioms Deletion.rank_scalar
#print axioms Deletion.Breakdown.control_rank
