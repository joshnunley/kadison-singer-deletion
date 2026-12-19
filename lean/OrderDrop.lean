import RealSlope
import Mathlib.Tactic.FunProp

noncomputable section
open scoped Classical
open Polynomial Filter Topology
namespace Deletion

/-- A one-sided lower bound at zero, valid on a sufficiently short interval. -/
def FloorAt (f : ℝ → ℝ) (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, c*x^d ≤ f x

variable {p : ℂ[X]} {d m : ℕ} {c : ℝ}

def realSection (p : ℂ[X]) (x : ℝ) := (p.eval (x:ℂ)).re

theorem continuous_realSection (p : ℂ[X]) : Continuous (realSection p) :=
  Complex.continuous_re.comp (p.continuous.comp Complex.continuous_ofReal)

theorem realSection_divX (p : ℂ[X]) (e : realSection p 0 = 0) (x : ℝ) :
    realSection p x = x * realSection p.divX x := by
  have u := congrArg (fun q : ℂ[X] => (q.eval (x:ℂ)).re) p.divX_mul_X_add
  simp only [eval_add,eval_mul,eval_X,eval_C,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at u
  simp only [realSection,Complex.ofReal_zero,← coeff_zero_eq_eval_zero] at e
  rw [e,add_zero,mul_comm] at u
  exact u.symm

theorem FloorAt.pos {f : ℝ → ℝ} (b : FloorAt f 0) (v : Continuous f) : 0 < f 0 := by
  obtain ⟨a,ha,q⟩ := b
  simp only [pow_zero,mul_one] at q
  exact ha.trans_le (ge_of_tendsto (v.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto q)

/-- Integral order of vanishing rounds a power estimate down. -/
theorem floor_power (hc : 0 < c)
    (h : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < realSection p x)
    (b : ∀ᶠ x in 𝓝[>] (0:ℝ), c*x^(d*(m+1)+m) ≤ (realSection p x)^(m+1)) :
    FloorAt (realSection p) d := by
  induction d generalizing p <;> (
    have u : 0 ≤ realSection p 0 :=
      ge_of_tendsto ((continuous_realSection p).continuousWithinAt
        (x:=0) (s:=Set.Ioi 0)).tendsto (h.mono fun _ e => e.le)
    rcases u.eq_or_lt with z|z
    case inr =>
      obtain ⟨a,ha,e⟩ := exists_between z
      refine ⟨a,ha,?_⟩
      have l := ((continuous_realSection p).continuousAt (x:=0)).eventually (lt_mem_nhds e)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds l,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx ax hx'
      exact (mul_le_of_le_one_right ha.le (pow_le_one₀ (le_of_lt hx) (le_of_lt hx'))).trans (le_of_lt ax)
    simp only [realSection_divX p z.symm] at b)
  case zero.inl =>
    have limit : Tendsto (fun x : ℝ => x*(realSection p.divX x)^(m+1))
        (𝓝[>] 0) (𝓝 0) := by
      have r := (continuous_id.mul ((continuous_realSection p.divX).pow (m+1))).continuousWithinAt
        (x:=(0:ℝ)) (s:=Set.Ioi 0)
      simpa [Pi.pow_def,Pi.mul_def,id_def] using r.tendsto
    apply False.elim
    apply hc.not_ge
    apply ge_of_tendsto limit
    filter_upwards [self_mem_nhdsWithin,b] with x hx g
    change 0 < x at hx
    rw [zero_mul,zero_add,mul_pow,pow_succ, mul_assoc, mul_comm c] at g
    exact le_of_mul_le_mul_left g (by positivity)
  case succ.inl d ih =>
    have a : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < realSection p.divX x := by
      filter_upwards [self_mem_nhdsWithin,h] with x hx y
      rw [realSection_divX p z.symm] at y
      exact pos_of_mul_pos_right y (le_of_lt hx)
    have k : ∀ᶠ x in 𝓝[>] (0:ℝ), c*x^(d*(m+1)+m) ≤ (realSection p.divX x)^(m+1) := by
      filter_upwards [self_mem_nhdsWithin,b] with x hx g
      change 0 < x at hx
      rw [Nat.succ_mul,add_right_comm, pow_add x _ (m+1),mul_pow,← mul_assoc,mul_comm _ (x^_)] at g
      exact le_of_mul_le_mul_left g (by positivity)
    obtain ⟨a,ha,q⟩ := ih a k
    refine ⟨a,ha,?_⟩
    filter_upwards [self_mem_nhdsWithin,q] with x hx e
    rw [realSection_divX p z.symm,pow_succ,← mul_assoc,mul_comm]
    exact mul_le_mul_of_nonneg_left e (le_of_lt hx)

end Deletion

#print axioms Deletion.continuous_realSection
#print axioms Deletion.realSection_divX
#print axioms Deletion.FloorAt.pos
#print axioms Deletion.floor_power
