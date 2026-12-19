import RankRay

noncomputable section
open scoped Classical
open Polynomial Finset
namespace Deletion

variable {n k : ℕ} {p q : ℂ[X]} {l c : Fin n → ℝ}

/-- Bound each reciprocal factor by the sum of the padded reciprocals. -/
theorem Breakdown.price (b : Breakdown p q l c) (h : (active l).card ≤ k) :
    (∏ i, (1+(k:ℝ)*l i))⁻¹ ≤ ((k:ℝ)*(1-rate p k))^k := by
  let y (i) := (1+(k:ℝ)*l i)⁻¹
  have v (i) : 0 < y i := by
    have := b.pos i
    unfold y
    positivity
  have eq : (k:ℝ)*(1-rate p k) =
      (k:ℝ) - (active l).card + ∑ i ∈ active l, y i := by
    rw [b.on_active (by positivity),mul_sub,mul_one,mul_sum]
    have e (i) : (k:ℝ)*(l i/(1+(k:ℝ)*l i)) = 1-y i := by
      have := b.pos i
      unfold y
      field_simp
      ring
    simp only [e,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    ring
  have prod : (∏ i, (1+(k:ℝ)*l i))⁻¹ = ∏ i ∈ active l, y i := by
    rw [← Finset.prod_inv_distrib]
    symm
    exact prod_filter_of_ne fun i _ e z => e (by simp [y,z])
  rw [prod,eq]
  rcases h.eq_or_lt with e|e
  · rw [e,sub_self,zero_add]
    have aux : (∏ i ∈ active l, y i) ≤
        ∏ _i ∈ active l, (∑ j ∈ active l, y j) :=
      prod_le_prod (fun i _ => (v i).le) (fun i hi =>
        single_le_sum (fun j _ => (v j).le) hi)
    simpa only [prod_const,e] using aux
  · refine le_trans (prod_le_one (fun i _ => (v i).le) (fun i _ => ?_))
      (one_le_pow₀ (by
        have r : ((active l).card:ℝ) + 1 ≤ k := by exact_mod_cast e
        linarith [sum_nonneg (s:=active l) (f:=y) (fun i _ => (v i).le)]))
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg (by positivity) (b.pos i)))

end Deletion

#print axioms Deletion.Breakdown.price
