import Diagonal

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder
variable {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : HilbertBasis κ ℂ E} {T : E →L[ℂ] E} {ε : ℝ} {F : Finset κ}
variable {f g : κ → ℂ} {a : ℝ}

theorem operator_positive (h : ∀ x, 0 ≤ ⟪T x,x⟫_ℂ) : 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive,ContinuousLinearMap.isPositive_iff_complex]
  intro x
  exact ⟨Complex.conj_eq_iff_re.mp (h x).star_eq,(Complex.nonneg_iff.mp (h x)).1⟩

theorem Acts.positive (p : Acts b T f) (h : ∀ i, 0 ≤ f i) : 0 ≤ T := by
  apply operator_positive
  intro x
  rw [← b.tsum_inner_mul_inner]
  apply tsum_nonneg
  intro i
  rw [← inner_conj_symm,← b.repr_apply_apply,← b.repr_apply_apply,p,map_mul,
    ← Complex.star_def,(h i).star_eq,mul_assoc]
  exact mul_nonneg (h i) (star_mul_self_nonneg _)

theorem entry_positive (b : HilbertBasis κ ℂ E) (h : 0 ≤ T) (i : κ) : 0 ≤ entry b T i :=
  ((ContinuousLinearMap.nonneg_iff_isPositive T).mp h).inner_nonneg_right _

theorem entry_bound (b : HilbertBasis κ ℂ E) (T : Op E) (i : κ) :
    ‖entry b T i‖ ≤ ‖T‖ := by
  have t := (norm_inner_le_norm (𝕜:=ℂ) (b i) (T (b i))).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm (b i)) (norm_nonneg _))
  simpa [entry,b.orthonormal.1 i] using t

def dropOff (b : HilbertBasis κ ℂ E) (T : Op E) : diagonal b :=
  ⟨multiplier b (entry b T) ‖T‖ (entry_bound b T),_,multiplier_acts _ _ _ _⟩

theorem drop_acts (b : HilbertBasis κ ℂ E) (T : Op E) :
    Acts b (dropOff b T).val (entry b T) := multiplier_acts _ _ _ _

theorem drop_entry (b : HilbertBasis κ ℂ E) (T : Op E) :
    entry b (dropOff b T).val = entry b T := (drop_acts b T).entry_eq

theorem drop_diag (D : diagonal b) : dropOff b D.val = D := diag_ext (drop_entry b D.val)

variable [CompleteSpace E]

def expect (b : HilbertBasis κ ℂ E) : Op E →ₚ[ℂ] (diagonal b) :=
  PositiveLinearMap.mk₀ {
    toFun := dropOff b
    map_add' := fun S T => Subtype.ext (by
      have p := (drop_acts b S).add (drop_acts b T)
      exact (drop_acts b (S+T)).unique (by unfold entry; simpa [entry,inner_add_right] using p))
    map_smul' := fun c T => Subtype.ext (by
      have p := (drop_acts b T).scale c
      exact (drop_acts b (c • T)).unique (by unfold entry; simpa [entry,inner_smul_right] using p)) }
    (fun T h => (drop_acts b T).positive (entry_positive b h))

end Deletion

#print axioms Deletion.operator_positive
#print axioms Deletion.Acts.positive
#print axioms Deletion.entry_positive
#print axioms Deletion.entry_bound
#print axioms Deletion.drop_acts
#print axioms Deletion.drop_entry
#print axioms Deletion.drop_diag
