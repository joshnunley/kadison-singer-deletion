import Count
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder
variable {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : HilbertBasis κ ℂ E} {T : E →L[ℂ] E} {ε : ℝ} {F : Finset κ}

def synthesis (b : HilbertBasis κ ℂ E) (F : Finset κ) (x : F → ℂ) : E :=
  ∑ i : F, x i • b i

def corner (b : HilbertBasis κ ℂ E) (F : Finset κ) (T : E →L[ℂ] E) : Mat F :=
  Matrix.of fun i j => ⟪b i, T (b j)⟫_ℂ

theorem corner_form (b : HilbertBasis κ ℂ E) (F : Finset κ) (T : E →L[ℂ] E) (x : F → ℂ) :
    form (corner b F T) x = ⟪synthesis b F x,T (synthesis b F x)⟫_ℂ := by
  simp only [synthesis,form,Matrix.mulVec,dotProduct,corner,Matrix.of_apply,Pi.star_apply,
    map_sum,map_smul,sum_inner,inner_smul_left,inner_sum,inner_smul_right]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Complex.star_def]; ring

theorem corner_one (b : HilbertBasis κ ℂ E) (F : Finset κ) :
    corner b F 1 = 1 := by
  ext i j
  simp [corner,orthonormal_iff_ite.mp b.orthonormal,Matrix.one_apply]

theorem corner_pos (b : HilbertBasis κ ℂ E) (F : Finset κ) (h : 0 ≤ T) :
    (corner b F T).PosSemidef := by
  have e := (ContinuousLinearMap.nonneg_iff_isPositive _).mp h
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun x => ?_⟩
  · unfold Matrix.IsHermitian
    ext i j
    simp only [Matrix.conjTranspose_apply,corner,Matrix.of_apply,Complex.star_def,inner_conj_symm]
    exact e.isSymmetric _ _
  change 0 ≤ form _ _
  rw [corner_form]
  exact e.inner_nonneg_right _

theorem corner_le (b : HilbertBasis κ ℂ E) (F : Finset κ) {S : E →L[ℂ] E}
    (h : S ≤ T) : corner b F S ≤ corner b F T := by
  have e : corner b F (T-S) = corner b F T - corner b F S := by ext; simp [corner,inner_sub_right]
  rw [Matrix.le_iff,← e]
  exact corner_pos b F ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr h)

theorem corner_norm (b : HilbertBasis κ ℂ E) (F : Finset κ) (x : F → ℂ) :
    (form 1 x).re = ‖synthesis b F x‖^2 := by
  rw [← corner_one b F,corner_form,one_apply_eq_self,inner_self_eq_norm_sq_to_K]
  norm_cast

end Deletion

#print axioms Deletion.corner_form
#print axioms Deletion.corner_one
#print axioms Deletion.corner_pos
#print axioms Deletion.corner_le
#print axioms Deletion.corner_norm
