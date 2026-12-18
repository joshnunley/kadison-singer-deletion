import Singular
import Initial

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}
open Filter Topology

theorem trace_cap (h : A ≤ 1) : A.trace.re ≤ A.rank := by
  have m : A.IsHermitian := by
    have k := isHermitian_one.sub (Matrix.le_iff.mp h).isHermitian
    rwa [sub_sub_cancel] at k
  have e := (CFC.le_one_iff (R:=ℝ) A (isHermitian_iff_isSelfAdjoint.mp m)).mp h
  rw [m.trace_eq_sum_eigenvalues,Complex.re_sum,m.rank_eq_card_non_zero_eigs,
    Fintype.card_subtype]
  change ∑ i, ((m.eigenvalues i:ℝ):ℂ).re ≤ _
  simp only [Complex.ofReal_re]
  rw [← sum_filter_of_ne (p:=fun i => m.eigenvalues i ≠ 0) (fun _ _ a => a)]
  exact (sum_le_sum (fun i _ => e _ (m.eigenvalues_mem_spectrum_real i))).trans_eq (by simp)

theorem inv_trace_nonneg (m : H.PosDef) (u : A.PosSemidef) :
    0 ≤ (H⁻¹ * A).trace.re := by
  let U := CFC.sqrt H⁻¹
  have v : Uᴴ = U := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have g := (u.mul_mul_conjTranspose_same U).trace_nonneg
  rw [trace_mul_cycle,v,show U*U = H⁻¹ from CFC.sqrt_mul_sqrt_self _ m.inv.posSemidef.nonneg] at g
  exact (Complex.nonneg_iff.mp g).1

theorem scale_trace (m : H.PosDef) (u : A.PosSemidef) (ht : 0 < t) :
    t * (((H+t • A)⁻¹ * A).trace.re) ≤ A.rank := by
  let S := H+t • A
  have g : S.PosDef := m.add_posSemidef (u.smul ht.le)
  let U := CFC.sqrt S⁻¹
  have v : Uᴴ = U := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have b : U*U = S⁻¹ := CFC.sqrt_mul_sqrt_self _ g.inv.posSemidef.nonneg
  have d : (t • U)*A*Uᴴ ≤ (1 : Mat ι) := by
    have k : U*S*Uᴴ = 1 := by
      rw [v,mul_eq_one_comm,← mul_assoc,b]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
    unfold S at k
    rw [mul_add,Matrix.mul_smul,← Matrix.smul_mul,add_mul] at k
    exact (le_add_of_nonneg_left (m.posSemidef.mul_mul_conjTranspose_same U).nonneg).trans_eq k
  have r := (Matrix.rank_mul_le_left ((t • U)*A) Uᴴ).trans (Matrix.rank_mul_le_right (t • U) A)
  have k := (trace_cap d).trans (Nat.cast_le.mpr r)
  rw [Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_mul_cycle,v,b,Complex.real_smul,
    Complex.re_ofReal_mul] at k
  exact k

def Tail (f : Mat ι × ℂ → ℂ) (H A : Mat ι) (k : ℕ) :=
  ∀ t : ℝ, 0 < t → t * barrier f (H+t • A) A ≤ k

theorem start_tail (m : H.PosDef) (u : A.PosSemidef) {k : ℕ} (r : A.rank ≤ k) :
    Tail deltaForm H A k := by
  intro t ht
  rw [det_rate (m.add_posSemidef (u.smul ht.le))]
  exact (scale_trace m u ht).trans (Nat.cast_le.mpr r)

end Deletion

#print axioms Deletion.trace_cap
#print axioms Deletion.inv_trace_nonneg
#print axioms Deletion.scale_trace
#print axioms Deletion.start_tail
