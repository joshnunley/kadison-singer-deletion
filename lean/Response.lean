import RealSlope

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}
variable {n : ℕ} {l c : Fin n → ℝ}

def score (p q : ℂ[X]) (t : ℝ) :=
  (q.eval (t:ℂ) / p.eval (t:ℂ)).re

/-- Minus the derivative of the quotient, taking real parts. -/
def loss (p q : ℂ[X]) (t : ℝ) :=
  (q.eval (t:ℂ) / p.eval (t:ℂ) * slope p t -
    (derivative q).eval (t:ℂ) / p.eval (t:ℂ)).re

theorem score_step (h : Negative p) (hr : r < 0) (ht : 0 ≤ t) :
    score ((X-C (r:ℂ))*p) (C a*p+(X-C (r:ℂ))*q) t = a.re/(t-r) + score p q t := by
  have u := h.away ht
  have b : (t:ℂ)-r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hr.trans_le ht).ne')
  rw [← Complex.ofReal_sub] at b
  simp only [score,eval_add,eval_mul,eval_sub,eval_X,eval_C,add_div,
    mul_div_mul_right _ _ u,mul_div_mul_left _ _ b,Complex.add_re,← Complex.ofReal_sub,
    Complex.div_ofReal_re]

theorem loss_step (h : Negative p) (hr : r < 0) (ht : 0 ≤ t) :
    loss ((X-C (r:ℂ))*p) (C a*p+(X-C (r:ℂ))*q) t = a.re/(t-r)^2 + loss p q t := by
  have u := h.away ht
  have b : (t:ℂ)-r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hr.trans_le ht).ne')
  unfold loss
  rw [h.step hr ht]
  rw [show a.re/(t-r)^2 = (a/((t:ℂ)-r)^2).re by
    rw [← Complex.ofReal_sub,← Complex.ofReal_pow,Complex.div_ofReal_re],← Complex.add_re]
  congr 1
  simp only [map_add,derivative_mul,derivative_C,derivative_X_sub_C,zero_mul,zero_add,
    one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,slope]
  field_simp
  ring

theorem loss_ratio (h : Negative p) (ht : 0 ≤ t) (k : 0 < 1-rate p t) :
    (readAt q t / readAt p t).re = score p q t + loss p q t/(1-rate p t) := by
  rw [score,loss,← Complex.div_ofReal_re,← Complex.add_re,h.readAt_eq ht]
  congr 1
  have m : ((1-rate p t:ℝ):ℂ) ≠ 0 := by exact_mod_cast k.ne'
  rw [← h.rate_real ht,readAt,div_mul_eq_div_div,sub_div]
  generalize q.eval (t:ℂ) / p.eval (t:ℂ) = x
  rw [div_eq_iff m,add_mul,div_mul_cancel₀ _ m]
  push_cast
  ring

end Deletion

#print axioms Deletion.score_step
#print axioms Deletion.loss_step
#print axioms Deletion.loss_ratio
