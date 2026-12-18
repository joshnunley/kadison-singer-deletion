import Allocate

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq R] {U : I → Mat ι}
variable {J : I → Type} [∀ i, Fintype (J i)]

def quota (R : Type) [Fintype R] (ε : ℝ) :=
  (Real.sqrt ε + Real.sqrt (Fintype.card R : ℝ)⁻¹)^2

variable [Nonempty ι] {ε : ℝ}

theorem partition (R : Type) [Fintype R] [Nonempty R] [DecidableEq R]
    (e : ∀ i, (U i).PosSemidef) (he : 0 ≤ ε)
    (h : ∀ i, (U i).trace.re ≤ ε) (s : ∑ i, U i ≤ 1) :
    ∃ w : I → R, ∀ j, (∑ i, if j = w i then U i else 0) ≤
       quota R ε • (1 : Mat ι) := by
  let t := Real.sqrt (Fintype.card R : ℝ)⁻¹
  let a := Real.sqrt ε
  have u : 0 < t := by unfold t; positivity
  have v : 0 ≤ a := Real.sqrt_nonneg _
  have k : a*t*(a/t) = ε := by
    rw [mul_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ u.ne']
    exact Real.mul_self_sqrt he
  obtain ⟨w,l⟩ := uniform_bound R e (mul_nonneg v u.le) (div_nonneg v u.le)
    (fun i => (h i).trans_eq k.symm) s
  have q : (a*t+(Fintype.card R : ℝ)⁻¹)*(1+a/t) = quota R ε := by
    change _ = (a+t)^2
    rw [← show t^2 = (Fintype.card R:ℝ)⁻¹ from Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [q] at l
  exact ⟨w,l⟩

def outer (v : ι → ℂ) := vecMulVec v (star v)

omit [DecidableEq ι] [Nonempty ι] in
theorem outer_pos (v : ι → ℂ) : (outer v).PosSemidef := posSemidef_vecMulVec_self_star v

omit [DecidableEq ι] [Nonempty ι] in
theorem outer_trace (v : EuclideanSpace ℂ ι) : (outer v).trace.re = ‖v‖^2 := by
  rw [outer,trace_vecMulVec,dotProduct,Complex.re_sum,EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun i _ => by simp [Complex.mul_conj,Complex.sq_norm]

theorem vectors (p : ∀ i, Law (J i)) (v : ∀ i, J i → EuclideanSpace ℂ ι)
    (he : 0 ≤ ε) (h : ∀ i, ∑ j, (p i).w j * ‖v i j‖^2 ≤ ε)
    (s : ∑ i, (p i).mean (fun j => outer (v i j)) ≤ 1) :
    ∃ w : ∀ i, J i, ∑ i, outer (v i (w i)) ≤ (1+Real.sqrt ε)^2 • (1 : Mat ι) := by
  refine choose_isotropic (u:=fun i j => outer (v i j)) (p:=p)
    (fun _ _ => outer_pos _) he (fun i => ?_) s
  simpa only [means,Law.mean,trace_sum,Complex.re_sum,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul,outer_trace] using h i

theorem frame_partition (R : Type) [Fintype R] [Nonempty R] [DecidableEq R]
    (v : I → EuclideanSpace ℂ ι) (he : 0 ≤ ε)
    (h : ∀ i, ‖v i‖^2 ≤ ε) (s : ∑ i, outer (v i) ≤ 1) :
    ∃ w : I → R, ∀ j, (∑ i, if j = w i then outer (v i) else 0) ≤
       quota R ε • (1 : Mat ι) :=
  partition R (fun _ => outer_pos _) he (fun i => by rw [outer_trace]; exact h i) s

end Deletion

#print axioms Deletion.partition
#print axioms Deletion.outer_pos
#print axioms Deletion.outer_trace
#print axioms Deletion.vectors
#print axioms Deletion.frame_partition
