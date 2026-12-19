import Saving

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

variable [Fintype I] [Nonempty ι]

theorem envelope_saving {τ : I → ℝ} (m : H.PosDef) (e : ∀ i j, (u i j).PosSemidef)
    (ht : ∀ i, 0 < τ i) (b : ∀ i, (H⁻¹ * means p u i).trace.re ≤ 1-1/τ i) :
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ H + ∑ i, τ i • means p u i -
      ((H⁻¹).trace.re)⁻¹ • (1 : Mat ι) := by
  have y := inv_trace_nonneg m PosSemidef.one
  rw [Matrix.mul_one] at y
  refine schedule_saving m e
    (fun i => available_of_small m ((p i).semidefinite (e i)) (ht i) (b i))
    PosSemidef.one (inv_nonneg.mpr y) ?_
  rw [Matrix.mul_one]
  rcases y.eq_or_lt with z|z
  · rw [← z,mul_zero]; norm_num
  exact le_of_eq (inv_mul_cancel₀ z.ne')

set_option maxHeartbeats 800000 in
/-- The unrestricted scalar estimate also has an explicit dimension correction. -/
theorem isotropic_saving {ε : ℝ} (e : ∀ i j, (u i j).PosSemidef) (he : 0 < ε)
    (h : ∀ i, (means p u i).trace.re ≤ ε) (s : ∑ i, means p u i ≤ 1) :
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤
      ((1+Real.sqrt ε)^2 - Real.sqrt ε*(1+Real.sqrt ε)/Fintype.card ι) • (1 : Mat ι) := by
  let x := Real.sqrt ε
  let a := x*(1+x)
  have hx : 0 < x := by unfold x; positivity
  have ha : 0 < a := by unfold a; positivity
  have fees (i) : Available deltaForm (a • (1 : Mat ι)) (means p u i) (1+x) := by
    apply available_of_small (PosDef.one.smul ha) ((p i).semidefinite (e i)) (by positivity)
    rw [at_scalar ha,div_le_iff₀ ha]
    refine (h i).trans_eq ?_
    unfold a
    have eq : x^2 = ε := Real.sq_sqrt he.le
    rw [← eq]
    field_simp
    ring
  have c : a/Fintype.card ι * ((a • (1 : Mat ι))⁻¹ * 1).trace.re ≤ 1 := by
    rw [at_scalar ha,trace_one,Complex.natCast_re]
    exact le_of_eq (by field_simp)
  obtain ⟨w,y⟩ := schedule_saving (PosDef.one.smul ha) e fees PosSemidef.one (by positivity) c
  refine ⟨w,y.trans ?_⟩
  rw [← Finset.smul_sum,show (1+Real.sqrt ε)^2 = a+(1+x) by change (1+x)^2 = _; unfold a; ring,
    sub_smul,add_smul a (1+x)]
  exact sub_le_sub (add_le_add (le_refl (a • (1 : Mat ι))) (smul_le_smul_of_nonneg_left s (by positivity : 0 ≤ 1+x))) le_rfl

end Deletion

#print axioms Deletion.envelope_saving
#print axioms Deletion.isotropic_saving
