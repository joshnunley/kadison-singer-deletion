import Pure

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

omit [CompleteSpace E] in
theorem diag_mul_nonneg (p : 0 ≤ P) (q : 0 ≤ Q) : 0 ≤ P*Q :=
  ((diag_acts P).mul (diag_acts Q)).positive (fun i =>
    mul_nonneg (entry_positive b p i) (entry_positive b q i))

def onPart (φ : diagonal b →ₚ[ℂ] ℂ) (P : diagonal b) (p : 0 ≤ P) : diagonal b →ₚ[ℂ] ℂ :=
  φ.comp (PositiveLinearMap.mk₀ (LinearMap.mulLeft ℂ P) (fun _ h => diag_mul_nonneg p h))

theorem onPart_one (φ : diagonal b →ₚ[ℂ] ℂ) (p : 0 ≤ P) :
    onPart φ P p 1 = φ P := congrArg φ (mul_one _)

theorem Pure.projection (e : Pure φ) (p : 0 ≤ P) (q : 0 ≤ 1-P) (i : P*P=P) :
    φ P = 0 ∨ φ P = 1 := by
  by_cases h : φ P = 0
  · exact Or.inl h
  right
  by_cases k : φ (1-P) = 0
  · rwa [map_sub,e.1,sub_eq_zero,eq_comm] at k
  have m : 0 < onPart φ P p 1 := (onPart_one φ p).symm ▸
    lt_of_le_of_ne (φ.map_nonneg p) (Ne.symm h)
  have n : 0 < onPart φ (1-P) q 1 := (onPart_one φ q).symm ▸
    lt_of_le_of_ne (φ.map_nonneg q) (Ne.symm k)
  have g := e.split m n (fun x => by
    change φ x = φ (P*x) + φ ((1-P)*x)
    rw [← map_add,← add_mul,show P + (1-P) = 1 by abel,one_mul])
  rw [← g]
  change (φ (P*1))⁻¹ * φ (P*P) = 1
  rw [i,mul_one,inv_mul_cancel₀ h]

end Deletion

#print axioms Deletion.diag_mul_nonneg
#print axioms Deletion.onPart_one
#print axioms Deletion.Pure.projection
