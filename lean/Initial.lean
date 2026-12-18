import Trace

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {p : ∀ i, Law (J i)} {u : ∀ i, J i → Mat ι}

theorem det_above (h : H.PosDef) : Above deltaForm H :=
  ⟨(Complex.pos_iff.mp h.det_pos).1,fun _ k => (Complex.pos_iff.mp (h.add k).det_pos).1⟩

theorem det_rate (h : H.PosDef) (A : Mat ι) :
    barrier deltaForm H A = (H⁻¹*A).trace.re := by
  unfold barrier read partialAt
  rw [det_ray h (base H) (vec A) rfl]
  change (H.det*(H⁻¹*A).trace / H.det).re = _
  rw [mul_div_cancel_left₀ _ h.det_pos.ne']

theorem at_scalar {a : ℝ} (ha : 0 < a) (A : Mat ι) :
    ((a • (1 : Mat ι))⁻¹*A).trace.re = A.trace.re/a := by
  have e : (a • (1 : Mat ι))⁻¹ = a⁻¹ • (1 : Mat ι) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  rw [e,Matrix.smul_mul,one_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,div_eq_inv_mul]

end Deletion

#print axioms Deletion.det_above
#print axioms Deletion.det_rate
#print axioms Deletion.at_scalar
