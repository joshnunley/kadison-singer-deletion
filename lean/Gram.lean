import Partition

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}

theorem dual_gram (ht : 0 < t) (h : A*Aᴴ ≤ t • (1 : Mat ι)) :
    Aᴴ*A ≤ t • (1 : Mat ι) := by
  let D := t • (1 : Mat ι) - Aᴴ*A
  have d : Dᴴ = D := by
    simp [D,Matrix.conjTranspose_smul]
  have e := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same A
  have v : Aᴴ * (t • (1 : Mat ι) - A*Aᴴ) * A + Dᴴ*D = t • D := by
    rw [d,show Aᴴ * (t • (1 : Mat ι) - A*Aᴴ) * A = (Aᴴ*A)*D by
      simp only [D,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.mul_one,Matrix.mul_assoc]]
    rw [← Matrix.add_mul,show Aᴴ*A+D = t • (1 : Mat ι) by unfold D; abel,
      Matrix.smul_mul,Matrix.one_mul]
  have k := e.add (posSemidef_conjTranspose_mul_self D)
  rw [v] at k
  apply Matrix.le_iff.mpr
  have g := k.smul (inv_nonneg.mpr ht.le)
  rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at g
  exact g

theorem factor (h : 0 ≤ A) : ∃ V : Mat ι, V * Vᴴ = A ∧ Vᴴ * V = A := by
  have v := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  exact ⟨CFC.sqrt A,by rw [v,CFC.sqrt_mul_sqrt_self A h],by rw [v,CFC.sqrt_mul_sqrt_self A h]⟩

omit [DecidableEq ι] in
theorem gram_form (A : Mat ι) (x : ι → ℂ) :
    form (Aᴴ*A) x = star (A *ᵥ x) ⬝ᵥ A *ᵥ x := by
  rw [form,← Matrix.mulVec_mulVec,dotProduct_mulVec,star_mulVec]

omit [DecidableEq ι] in
theorem form_le (e : A ≤ B) (x : ι → ℂ) : (form A x).re ≤ (form B x).re := by
  have u := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp e).dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re] at u
  exact sub_nonneg.mp u

omit [DecidableEq ι] in
theorem real_form (t : ℝ) (A : Mat ι) (x : ι → ℂ) :
    (form (t • A) x).re = t*(form A x).re := by
  rw [form,smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]; rfl

omit [DecidableEq ι] in
theorem columns (A : Mat ι) : ∑ i, outer (A.col i) = A*Aᴴ := by
  ext j k
  simp [Matrix.sum_apply,outer,vecMulVec,Matrix.mul_apply,col]

omit [DecidableEq ι] in
theorem column_trace (A : Mat ι) (i : ι) : (outer (A.col i)).trace = (Aᴴ*A) i i := by
  simp [outer,trace_vecMulVec,Matrix.mul_apply,col,dotProduct,mul_comm]

end Deletion

#print axioms Deletion.dual_gram
#print axioms Deletion.factor
#print axioms Deletion.gram_form
#print axioms Deletion.form_le
#print axioms Deletion.real_form
#print axioms Deletion.columns
#print axioms Deletion.column_trace
