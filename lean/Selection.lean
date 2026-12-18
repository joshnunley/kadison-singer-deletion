import Envelope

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
variable [Fintype I] [Nonempty ι] {a b ε : ℝ}

/-- A matrix-valued envelope for a simultaneous choice from finite supports.
No normalization of the sum of the means is required. -/
theorem choose_sum (e : ∀ i j, (u i j).PosSemidef)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ i, (means p u i).trace.re ≤ a*b) :
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤
      (a*(1+b)) • (1 : Mat ι) + (1+b) • ∑ i, means p u i := by
  have k : ∀ δ : ℝ, 0 < δ → ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤
      ((a+δ)*(1+b)) • (1 : Mat ι) + (1+b) • ∑ i, means p u i := by
    intro δ d
    rw [Finset.smul_sum]
    apply envelope (τ:=fun _ => 1+b) (PosDef.one.smul (by positivity)) e (fun _ => by positivity)
    intro i
    rw [at_scalar (by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < (a+δ)*(1+b))).mpr
    refine (h i).trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right d.le) hb).trans_eq ?_)
    field_simp
    ring
  have s := finite_limit
    (f:=fun w _ => ∑ i, takeAt u w i)
    (g:=fun δ => ((a+δ)*(1+b)) • (1 : Mat ι) + (1+b) • ∑ i, means p u i)
    (fun _ => continuous_const) (by fun_prop) k
  simpa only [add_zero] using s

/-- Bownik's support-selection bound, in Loewner order. -/
theorem choose_isotropic (e : ∀ i j, (u i j).PosSemidef)
    (he : 0 ≤ ε) (h : ∀ i, (means p u i).trace.re ≤ ε) (s : ∑ i, means p u i ≤ 1) :
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ (1+Real.sqrt ε)^2 • (1 : Mat ι) := by
  obtain ⟨w,r⟩ := choose_sum e (Real.sqrt_nonneg ε) (Real.sqrt_nonneg ε)
    (fun i => (h i).trans_eq (Real.mul_self_sqrt he).symm)
  refine ⟨w,(r.trans (add_le_add_right (smul_le_smul_of_nonneg_left s (by positivity)) _)).trans_eq ?_⟩
  rw [← add_smul]
  congr 1
  ring

end Deletion

#print axioms Deletion.choose_sum
#print axioms Deletion.choose_isotropic
