import Deletions

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}

def rate (p : ℂ[X]) (t : ℝ) := (slope p (t:ℂ)).re

theorem Negative.step (n : Negative p) (hr : r < 0) (ht : 0 ≤ t) :
    slope ((X-C (r:ℂ))*p) t = 1/((t:ℂ)-r) + slope p t := by
  have b := n.away ht
  have e : (t:ℂ)-r ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (hr.trans_le ht).ne')
  simp only [slope,derivative_mul,derivative_X_sub_C,one_mul,eval_add,eval_mul,eval_sub,
    eval_X,eval_C]
  field_simp

theorem Negative.recurse (h : Negative p) {P : ℂ[X] → Prop}
    (base : ∀ a : ℂ, a ≠ 0 → P (C a))
    (step : ∀ r : ℝ, r < 0 → ∀ q, Negative q → P q → P ((X-C (r:ℂ))*q)) :
    P p := by
  induction p using Polynomial.degree_lt_wf.induction with
  | h p ih =>
    by_cases e : p.degree = 0
    · have d := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (natDegree_le_iff_degree_le.mpr (by simpa using e.le)))
      have n := h.ne
      rw [d] at n ⊢
      exact base _ (by simpa using n)
    obtain ⟨r,q,t,w,nq⟩ := h.split e
    have b : q.degree < p.degree := by
      rw [w,degree_mul,degree_X_sub_C]
      simpa using WithBot.add_lt_add_right (degree_ne_bot.mpr nq.ne)
        (show (0 : WithBot ℕ) < 1 by decide)
    rw [w]
    exact step r t q nq (ih q b nq)

theorem Negative.rate_real (n : Negative p) (ht : 0 ≤ t) :
    ((rate p t):ℂ) = slope p t := by
  refine n.recurse (P:=fun p => ((rate p t):ℂ) = slope p t) ?_ ?_
  · intro a _; simp [rate,slope]
  · intro r hr q nq ih
    unfold rate at ih ⊢
    rw [nq.step hr ht,Complex.add_re,Complex.ofReal_add,ih]
    rw [← Complex.ofReal_sub,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]

theorem Negative.rate_step (n : Negative p) (hr : r < 0) (ht : 0 ≤ t) :
    rate ((X-C (r:ℂ))*p) t = 1/(t-r) + rate p t := by
  apply Complex.ofReal_injective
  have g : Negative ((X-C (r:ℂ))*p) := by
    intro z hz
    simp only [eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at hz
    rcases hz with h|h
    · exact ⟨r,hr,h⟩
    exact n z h
  rw [g.rate_real ht,Complex.ofReal_add,n.rate_real ht,n.step hr ht]
  simp

def readAt (p : ℂ[X]) (t : ℝ) := p.eval (t:ℂ) - (derivative p).eval (t:ℂ)

theorem Negative.readAt_eq (n : Negative p) (ht : 0 ≤ t) :
    readAt p t = p.eval (t:ℂ) * ((1-rate p t:ℝ) : ℂ) := by
  rw [readAt,Complex.ofReal_sub,n.rate_real ht,Complex.ofReal_one,slope,
    mul_sub,mul_one,mul_div_cancel₀ _ (n.away ht)]

end Deletion

#print axioms Deletion.Negative.step
#print axioms Deletion.Negative.recurse
#print axioms Deletion.Negative.rate_real
#print axioms Deletion.Negative.rate_step
#print axioms Deletion.Negative.readAt_eq
