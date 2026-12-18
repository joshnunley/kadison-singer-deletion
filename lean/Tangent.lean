import Active

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}
variable {n : ℕ} {l c : Fin n → ℝ}
variable {m k : ℕ} {α : ℝ}

/-- A scalar budget valid up to and including the constant part of the bound. -/
def Fee (m : ℕ) (t α : ℝ) := t*((m:ℝ)+1-t)*α ≤ m*(t-1)

theorem Fee.down {β : ℝ} (h : Fee m t α) (ht : 0 < t) (s : t ≤ m+1) (l : β ≤ α) :
    Fee m t β :=
  (mul_le_mul_of_nonneg_left l (mul_nonneg ht.le (sub_nonneg.mpr s))).trans h

theorem tangent {x m : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    t*m^2*(x/(1+t*x)) ≤ t*(m+1-t)^2*x + (t-1)^2 := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (t*(m+1-t)*x-(t-1))]

theorem tangent_sum {S : Finset (Fin n)} (hm : 0 < m) (ht : 0 < t) (s : t ≤ m+1)
    (u : ∀ i, 0 ≤ l i) (e : Fee m t (∑ i ∈ S, l i)) (h : S.card ≤ m) :
    ∑ i ∈ S, l i/(1+t*l i) ≤ 1-1/t := by
  have a := sum_le_sum (s:=S) (fun i _ => tangent (m:=(m:ℝ)) (u i) ht)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at a
  have b := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr s)
  have c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h : (S.card:ℝ) ≤ m) (sq_nonneg (t-1))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < t*(m:ℝ)^2)
  rw [mul_sub,mul_one,show t*(m:ℝ)^2*(1/t) = m^2 by field_simp]
  linarith only [a,b,c]

theorem Breakdown.after_deletion (b : Breakdown p q l c)
    (hm : 0 < m) (ht : 0 < t) (s : t ≤ m+1)
    (e : Fee m t (rate p 0)) (h : (active l).card ≤ m+1)
    (i) (hi : i ∈ active l) :
    rate p t - l i/(1+t*l i) ≤ 1-1/t := by
  rw [b.on_active ht.le,← sum_erase_eq_sub hi]
  apply tangent_sum hm ht s b.pos
  · apply e.down ht s
    rw [b.totals.1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => b.pos j)
  rw [card_erase_of_mem hi]
  omega

end Deletion

#print axioms Deletion.Fee.down
#print axioms Deletion.tangent
#print axioms Deletion.tangent_sum
#print axioms Deletion.Breakdown.after_deletion
