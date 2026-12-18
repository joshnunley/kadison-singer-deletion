import Homogenize
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}

abbrev Mat (ι : Type) := Matrix ι ι ℂ

def form (A : Mat ι) (x : ι → ℂ) := star x ⬝ᵥ A *ᵥ x

def Upper (H : Mat ι) := ∀ x : ι → ℂ, x ≠ 0 → 0 < (form H x).im

omit [DecidableEq ι] in
theorem form_real (h : H.IsHermitian) (x : ι → ℂ) : (form H x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (star x ⬝ᵥ H *ᵥ x) = _
  have t := Matrix.star_dotProduct (H *ᵥ x) x
  rw [star_mulVec,h.eq,← dotProduct_mulVec] at t
  exact t.symm

omit [DecidableEq ι] in
theorem form_add (H A : Mat ι) (x : ι → ℂ) (z : ℂ) :
    form (H+z • A) x = form H x + z * form A x := by
  simp [form,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul]

omit [DecidableEq ι] in
theorem form_im (h : A.IsHermitian) (H : Mat ι) (x : ι → ℂ) (z : ℂ) :
    (form (H+z • A) x).im = (form H x).im + z.im * (form A x).re := by
  rw [form_add,Complex.add_im,Complex.mul_im,form_real h,mul_zero,zero_add]

omit [DecidableEq ι] in
theorem form_pos (h : A.PosDef) (hx : x ≠ 0) : 0 < (form A x).re :=
  h.re_dotProduct_pos hx

omit [DecidableEq ι] in
theorem form_cont (A : Mat ι) : Continuous (fun x => (form A x).re) :=
  Complex.continuous_re.comp (continuous_id.star.dotProduct
    (continuous_const.matrix_mulVec continuous_id))

omit [DecidableEq ι] in
theorem form_smul (A : Mat ι) (x : ι → ℂ) (c : ℝ) :
    (form A (c • x)).re = c*c * (form A x).re := by
  rw [form,star_smul,star_trivial,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    Complex.real_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,sub_zero,mul_assoc]
  rfl

omit [DecidableEq ι] in
theorem uniform_ratio (u : A.PosDef) (v : B.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℂ, x ≠ 0 → c * (form B x).re ≤ (form A x).re := by
  let S := Metric.sphere (0 : ι → ℂ) 1
  have b (x) (h : x ∈ S) : x ≠ (0 : ι → ℂ) := Metric.ne_of_mem_sphere h one_ne_zero
  have y := (form_cont A).continuousOn.div (s:=S) (form_cont B).continuousOn
    (fun x h => (form_pos v (b x h)).ne')
  obtain ⟨c,p,q⟩ := (isCompact_sphere _ _).exists_forall_le' y
    (a:=0) (fun x h => div_pos (form_pos u (b x h)) (form_pos v (b x h)))
  refine ⟨c,p,fun x hx => ?_⟩
  have a : ‖x‖⁻¹ • x ∈ S := by
    unfold S
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have m := (le_div_iff₀ (form_pos v (b _ a))).mp (q _ a)
  simp only [form_smul] at m
  rw [mul_left_comm] at m
  exact le_of_mul_le_mul_left m (by positivity)

theorem Upper.nonsingular (h : Upper H) : H.det ≠ 0 := by
  intro e
  obtain ⟨x,n,u⟩ := exists_mulVec_eq_zero_iff.mpr e
  have q := h x n
  simp [form,u] at q

end Deletion

#print axioms Deletion.form_real
#print axioms Deletion.form_add
#print axioms Deletion.form_im
#print axioms Deletion.form_pos
#print axioms Deletion.form_cont
#print axioms Deletion.form_smul
#print axioms Deletion.uniform_ratio
#print axioms Deletion.Upper.nonsingular
