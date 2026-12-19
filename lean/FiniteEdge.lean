import Saving
import Threshold

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Mat ι}
    {f : Mat ι × ℂ → ℂ} {n : ℕ} {t : ℝ}
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {p : ∀ i, Law (J i)} {u : ∀ i, J i → Mat ι}

theorem edge_strict {m ε : ℝ} (hm : 0 < m) (he : 0 < ε) (e : ε < cutoff m) :
    edge m ε < m+1 := by
  let r := 1-ε/m
  have a : 0 < r := sub_pos.mpr ((div_lt_one hm).mpr (e.trans_le (cutoff_le hm)))
  have q : (m * Real.sqrt r)^2 > (Real.sqrt ε)^2 := by
    rw [mul_pow,Real.sq_sqrt a.le,Real.sq_sqrt he.le]
    rw [cutoff,lt_div_iff₀ (by positivity)] at e
    unfold r
    rw [mul_sub,mul_one,show m^2*(ε/m) = m*ε by field_simp]
    linarith
  have v : 0 < (m * Real.sqrt r - Real.sqrt ε)^2 := by
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => q.ne (congrArg (· ^ 2) h.symm)))
  have id : m*(m+1-edge m ε) = (m * Real.sqrt r - Real.sqrt ε)^2 := by
    change m*(m+1-(Real.sqrt r + Real.sqrt ε)^2) = _
    rw [sub_sq,add_sq,mul_pow,Real.sq_sqrt he.le,Real.sq_sqrt a.le]
    unfold r
    field_simp
    ring
  exact sub_pos.mp (pos_of_mul_pos_right (id.symm ▸ v) hm.le)

variable [Fintype I] [Nonempty ι] {ε : ℝ}

/-- Below the cutoff the scalar bound improves by at least a/n. -/
theorem choose_rank_finite {m : ℕ} (hm : 0 < m) (he : 0 < ε) (d : ε < cutoff m)
    (e : ∀ i j, (u i j).PosSemidef)
    (r : ∀ i, (means p u i).rank ≤ m+1)
    (h : ∀ i, (means p u i).trace.re ≤ ε) (s : ∑ i, means p u i ≤ 1) :
    ∃ a t : ℝ, 0 < a ∧ a+t = edge m ε ∧ Step m t ∧
      t*(m+1-t)*ε ≤ m*(t-1)*a ∧ ∃ w : ∀ i, J i,
        ∑ i, takeAt u w i ≤ (edge m ε - a / Fintype.card ι) • (1 : Mat ι) := by
  obtain ⟨a,t,ha,g,_,b,c⟩ := tune_small hm he d.le
  have q := edge_strict (by positivity) he d
  have y : t < m+1 := by linarith
  have v : 0 < a := ha.lt_of_ne (by
    intro z
    rw [← z,mul_zero] at b
    exact (mul_pos (mul_pos g.pos (sub_pos.mpr y)) he).not_ge b)
  have k (i) : Fee m t ((a • (1 : Mat ι))⁻¹ * means p u i).trace.re := by
    rw [at_scalar v,Fee,← mul_div_assoc,div_le_iff₀ v]
    exact (mul_le_mul_of_nonneg_left (h i)
      (mul_nonneg g.pos.le (sub_nonneg.mpr g.bound))).trans b
  have z : (a / Fintype.card ι) * ((a • (1 : Mat ι))⁻¹ * 1).trace.re ≤ 1 := by
    rw [at_scalar v,Matrix.trace_one,Complex.natCast_re]
    exact le_of_eq (by field_simp)
  obtain ⟨w,f⟩ := rank_saving (PosDef.one.smul v) e (fun _ => g) r k
    PosSemidef.one (by positivity) z
  refine ⟨a,t,v,c,g,b,w,?_⟩
  rw [← Finset.smul_sum] at f
  rw [← c,sub_smul,add_smul]
  exact f.trans (sub_le_sub (add_le_add_right (smul_le_smul_of_nonneg_left s g.pos.le) _) le_rfl)

end Deletion

#print axioms Deletion.edge_strict
#print axioms Deletion.choose_rank_finite
