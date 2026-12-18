import Localize

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder
variable {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : HilbertBasis κ ℂ E} {T : E →L[ℂ] E} {ε : ℝ} {F : Finset κ}
variable [CompleteSpace E]
variable {P Q : diagonal b} {φ : diagonal b →ₚ[ℂ] ℂ}
variable {ψ : Op E →ₚ[ℂ] ℂ} {R : Type} [DecidableEq R] {w : κ → R} {j : R}

theorem sandwich (m : IsSelfAdjoint T) (P : Op E)
    (k : ∀ x, (⟪P x,T (P x)⟫_ℂ).re ≤ ε * ‖P x‖^2) :
    0 ≤ star P * ((ε:ℂ) • (1 : Op E) - T) * P := by
  apply operator_positive
  intro x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left,sub_apply,smul_apply,one_apply_eq_self,
    inner_sub_left,inner_smul_left,inner_self_eq_norm_sq_to_K]
  have v : ⟪T (P x),P x⟫_ℂ = ⟪P x,T (P x)⟫_ℂ := m.isSymmetric _ _
  have g : conj ⟪P x,T (P x)⟫_ℂ = ⟪P x,T (P x)⟫_ℂ := (inner_conj_symm _ _).trans v
  rw [v,Complex.conj_ofReal]
  change 0 ≤ (ε:ℂ)*(‖P x‖:ℂ)^2 - ⟪P x,T (P x)⟫_ℂ
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,
    sub_nonneg,Complex.le_def,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨k x,Complex.conj_eq_iff_im.mp g⟩

def Extends (φ : diagonal b →ₚ[ℂ] ℂ) (ψ : Op E →ₚ[ℂ] ℂ) :=
  ∀ D : diagonal b, ψ D.val = φ D

omit [CompleteSpace E] in
theorem Extends.unit (e : Extends φ ψ) (p : φ 1 = 1) : ψ 1 = 1 := (e 1).trans p

theorem Extends.bound (e : Extends φ ψ) (p : Pure φ) (h : 0 < ε) (s : ε ≤ 1)
    (m : IsSelfAdjoint T) (l : -1 ≤ T) (r : T ≤ 1) (z : ∀ i, entry b T i = 0) :
    (ψ T).re ≤ ε := by
  obtain ⟨w,k⟩ := infinite_paving (b:=b) h s l r z
  obtain ⟨j,d⟩ := p.choose_block w
  have a := ψ.map_nonneg (sandwich (ε:=ε) m (block b w j).val (fun x =>
    (le_abs_self _).trans (k j _ (block_supported b w j x))))
  have u := e.unit p.1
  rw [absorb u ((e _).trans d),map_sub,map_smul,u,smul_eq_mul,mul_one,
    sub_nonneg,Complex.le_def,Complex.ofReal_re] at a
  exact a.1

theorem Extends.nonpos (e : Extends φ ψ) (p : Pure φ)
    (m : IsSelfAdjoint T) (l : -1 ≤ T) (r : T ≤ 1) (z : ∀ i, entry b T i = 0) :
    (ψ T).re ≤ 0 := by
  by_contra! g
  have a := e.bound p (lt_min (half_pos g) zero_lt_one) (min_le_right _ _) m l r z
  exact (half_lt_self g).not_ge (a.trans (min_le_left _ _))

end Deletion

#print axioms Deletion.sandwich
#print axioms Deletion.Extends.unit
#print axioms Deletion.Extends.bound
#print axioms Deletion.Extends.nonpos
