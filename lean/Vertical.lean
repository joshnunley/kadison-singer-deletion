import RootSum

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}

/-- Directional derivative divided by its parent on a positive definite line. -/
structure Vertical (p q : ℂ[X]) : Prop where
  upper : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0
  sign : ∀ z : ℂ, 0 < z.im → (q.eval z / p.eval z).im ≤ 0
  bound : ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → z.im * ‖q.eval z / p.eval z‖ ≤ M

/-- After any common cancellation the numerator is a nonnegative real-part
multiple of the one-factor deletion at the root. -/
def Ordinary (p q : ℂ[X]) :=
  ∀ (r : ℝ) (h u v : ℂ[X]), p = h * ((X-C (r:ℂ)) * u) → q = h*v →
    ∃ c : ℂ, 0 ≤ c.re ∧ v.eval (r:ℂ) = c * u.eval (r:ℂ)

def up (r t : ℝ) : ℂ := r + (t:ℂ)*Complex.I

@[simp] theorem up_im (r t : ℝ) : (up r t).im = t := by simp [up]

theorem up_lim (r : ℝ) : Tendsto (up r) (𝓝[>] (0:ℝ)) (𝓝 (r:ℂ)) := by
  have h : Continuous (up r) := by unfold up; fun_prop
  simpa [up] using tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0) (h.tendsto 0)

theorem Vertical.cancel (d : Vertical p q) {h : ℂ[X]} (a : p = h * ((X-C (r:ℂ))*u))
    (b : q = h*v) (ht : 0 < t) :
    u.eval (up r t) ≠ 0 ∧ v.eval (up r t) / u.eval (up r t) =
      ((t:ℂ) * Complex.I) * (q.eval (up r t) / p.eval (up r t)) := by
  have z := d.upper (up r t) (by simpa)
  have e : p.eval (up r t) = h.eval (up r t) * (t * Complex.I * u.eval (up r t)) := by
    rw [a,eval_mul,eval_mul,eval_sub,eval_X,eval_C,up,add_sub_cancel_left]
  rw [e] at z
  obtain ⟨n,m⟩ := mul_ne_zero_iff.mp z
  obtain ⟨l,o⟩ := mul_ne_zero_iff.mp m
  refine ⟨o,?_⟩
  rw [e,b,eval_mul,mul_div_mul_left _ _ n]
  rw [← mul_div_assoc,mul_div_mul_left _ _ l]

theorem Vertical.ordinary (d : Vertical p q) : Ordinary p q := by
  intro r h u v a b
  have vu := v.continuous.continuousAt.tendsto.comp (up_lim r)
  have uu := u.continuous.continuousAt.tendsto.comp (up_lim r)
  by_cases n : u.eval (r:ℂ) = 0
  · obtain ⟨M,hm⟩ := d.bound
    refine ⟨0,by simp,?_⟩
    have l : ‖v.eval (r:ℂ)‖ ≤ M * ‖u.eval (r:ℂ)‖ := by
      refine le_of_tendsto_of_tendsto vu.norm (tendsto_const_nhds.mul uu.norm) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      obtain ⟨k,e⟩ := d.cancel a b ht
      change ‖v.eval (up r t)‖ ≤ M * ‖u.eval (up r t)‖
      rw [← div_le_iff₀ (norm_pos_iff.mpr k),← norm_div,e,norm_mul,norm_mul,
        Complex.norm_of_nonneg ht.le,Complex.norm_I,mul_one]
      simpa only [up_im] using hm (up r t) (by simpa)
    simpa [n] using l
  refine ⟨v.eval (r:ℂ) / u.eval (r:ℂ),?_,(div_mul_cancel₀ _ n).symm⟩
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (vu.div uu n)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  change 0 ≤ (v.eval (up r t) / u.eval (up r t)).re
  rw [(d.cancel a b ht).2,Complex.mul_re]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,
    Complex.mul_im,mul_zero,zero_mul,sub_zero,mul_one,add_zero,zero_sub]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le (d.sign _ (by simpa)))

end Deletion

#print axioms Deletion.up_im
#print axioms Deletion.up_lim
#print axioms Deletion.Vertical.cancel
#print axioms Deletion.Vertical.ordinary
