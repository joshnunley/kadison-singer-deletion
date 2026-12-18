import Squeeze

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

theorem Extends.real_bound (e : Extends φ ψ) (p : Pure φ)
    (m : IsSelfAdjoint T) (z : ∀ i, entry b T i = 0) : (ψ T).re ≤ 0 := by
  by_cases d : T = 0
  · simp [d]
  let c := ‖T‖⁻¹
  have a : 0 < c := inv_pos.mpr (norm_pos_iff.mpr d)
  let S := (c:ℂ) • T
  have n : ‖S‖ = 1 := by
    rw [show S = (c:ℂ) • T from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr d)
  have y : IsSelfAdjoint S := IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) m
  have l : -1 ≤ S := by
    have g := y.neg.le_algebraMap_norm_self
    rw [norm_neg,n,map_one] at g
    exact neg_le.mp g
  have r := y.le_algebraMap_norm_self
  rw [n,map_one] at r
  have t : ∀ i, entry b S i = 0 := by
    intro i
    rw [entry,show S = (c:ℂ) • T from rfl,smul_apply,inner_smul_right]
    exact mul_eq_zero_of_right _ (z i)
  have k := e.nonpos p y l r t
  unfold S at k
  rw [map_smul,smul_eq_mul,Complex.re_ofReal_mul] at k
  exact nonpos_of_mul_nonpos_right k a

theorem Extends.real_zero (e : Extends φ ψ) (p : Pure φ)
    (m : IsSelfAdjoint T) (z : ∀ i, entry b T i = 0) : (ψ T).re = 0 := by
  have h : ∀ i, entry b (-T) i = 0 := fun i => by
    rw [entry,neg_apply,inner_neg_right,neg_eq_zero]
    exact z i
  have u := e.real_bound p m.neg h
  rw [map_neg,Complex.neg_re,neg_nonpos] at u
  exact le_antisymm (e.real_bound p m z) u

theorem Extends.real_part (e : Extends φ ψ) (p : Pure φ)
    (z : ∀ i, entry b T i = 0) : (ψ T).re = 0 := by
  have m : IsSelfAdjoint (T + star T) := by rw [IsSelfAdjoint,star_add,star_star,add_comm]
  have h : ∀ i, entry b (T + star T) i = 0 := by
    intro i
    rw [entry,add_apply,inner_add_right,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm (T (b i)) (b i)]
    change entry b T i + conj (entry b T i) = 0
    simp [z]
  have k := e.real_zero p m h
  rw [map_add,map_star,Complex.add_re,Complex.star_def,Complex.conj_re] at k
  linarith

theorem Extends.vanish (e : Extends φ ψ) (p : Pure φ)
    (z : ∀ i, entry b T i = 0) : ψ T = 0 := by
  have h : ∀ i, entry b (Complex.I • T) i = 0 := fun i => by
    rw [entry,smul_apply,inner_smul_right]
    exact mul_eq_zero_of_right _ (z i)
  have k := e.real_part p h
  rw [map_smul,smul_eq_mul,Complex.mul_re,Complex.I_re,Complex.I_im] at k
  exact Complex.ext (e.real_part p z) (by rw [Complex.zero_im]; linarith)

end Deletion

#print axioms Deletion.Extends.real_bound
#print axioms Deletion.Extends.real_zero
#print axioms Deletion.Extends.real_part
#print axioms Deletion.Extends.vanish
