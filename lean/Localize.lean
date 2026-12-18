import Color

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

/-- Cauchy–Schwarz for the positive Gram form of the functional. -/
theorem annihilate (ψ : Op E →ₚ[ℂ] ℂ) {Q : Op E} (h : ψ (star Q * Q) = 0) (T : Op E) :
    ψ (star Q * T) = 0 := by
  have v : ‖ψ.toPreGNS Q‖ = 0 := by
    rw [ψ.preGNS_norm_def,ψ.ofPreGNS_toPreGNS,h]
    simp
  have u := norm_inner_le_norm (𝕜:=ℂ) (ψ.toPreGNS Q) (ψ.toPreGNS T)
  rw [v,zero_mul,ψ.preGNS_inner_def,ψ.ofPreGNS_toPreGNS,ψ.ofPreGNS_toPreGNS] at u
  exact norm_le_zero_iff.mp u

theorem absorb_left (h : ψ 1 = 1) (e : ψ P.val = 1) (p : 0 ≤ P) (i : P*P=P) (T : Op E) :
    ψ (P.val*T) = ψ T := by
  have y : star P.val = P.val := (show 0 ≤ P.val from p).star_eq
  have g : star (1-P.val) = 1-P.val := by rw [star_sub,star_one,y]
  have s : P.val*P.val=P.val := congrArg Subtype.val i
  have d : ψ (star (1-P.val) * (1-P.val)) = 0 := by
    rw [g,sub_mul,mul_sub P.val,one_mul,mul_one,s,sub_self,sub_zero,map_sub,h,e,sub_self]
  have v := annihilate ψ d T
  rw [g,sub_mul,one_mul,map_sub,sub_eq_zero] at v
  exact v.symm

theorem absorb_right (h : ψ 1 = 1) (e : ψ P.val = 1) (p : 0 ≤ P) (i : P*P=P) (T : Op E) :
    ψ (T*P.val) = ψ T := by
  have v := congrArg star (absorb_left h e p i (star T))
  rw [← map_star,← map_star,star_mul,star_star,
    (show 0 ≤ P.val from p).star_eq] at v
  exact v

theorem absorb (h : ψ 1 = 1) (e : ψ (block b w j).val = 1) (T : Op E) :
    ψ (star (block b w j).val * T * (block b w j).val) = ψ T := by
  have p := block_pos b w j
  have i := block_sq b w j
  rw [absorb_right h e p i,(show 0 ≤ (block b w j).val from p).star_eq,absorb_left h e p i]

end Deletion

#print axioms Deletion.annihilate
#print axioms Deletion.absorb_left
#print axioms Deletion.absorb_right
#print axioms Deletion.absorb
