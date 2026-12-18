import Positive

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open scoped ComplexOrder
variable {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
    [One V] [Module ℂ V] {φ α β : V →ₚ[ℂ] ℂ}

/-- A unital positive complex-linear functional that is extreme among such
functionals. The convex equation is written pointwise. -/
def Pure (φ : V →ₚ[ℂ] ℂ) :=
  φ 1 = 1 ∧ ∀ (a b : ℝ), 0 < a → 0 < b → a+b=1 →
  ∀ (α β : V →ₚ[ℂ] ℂ), α 1 = 1 → β 1 = 1 →
    (∀ A, φ A = (a:ℂ) * α A + (b:ℂ) * β A) → α = φ ∧ β = φ

def normalized (φ : V →ₚ[ℂ] ℂ) (h : 0 < φ 1) : V →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ ((φ 1)⁻¹ • φ.toLinearMap) fun _ z => by
    have e : 0 ≤ (φ 1)⁻¹ := by
      rw [← Complex.conj_eq_iff_re.mp h.le.star_eq,← Complex.ofReal_inv]
      exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (Complex.pos_iff.mp h).1.le,rfl⟩
    exact mul_nonneg e (φ.map_nonneg z)

theorem normalized_one (h : 0 < φ 1) : normalized φ h 1 = 1 := inv_mul_cancel₀ h.ne'

theorem normalized_scale (h : 0 < φ 1) (x : V) :
    ((φ 1).re : ℂ) * normalized φ h x = φ x := by
  change _ * ((φ 1)⁻¹ * φ x) = _
  rw [Complex.conj_eq_iff_re.mp h.le.star_eq,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

theorem Pure.split (p : Pure φ) (u : 0 < α 1) (v : 0 < β 1)
    (s : ∀ x, φ x = α x + β x) : normalized α u = φ := by
  have t := congrArg Complex.re ((s 1).symm.trans p.1)
  rw [Complex.add_re,Complex.one_re] at t
  exact (p.2 _ _ (Complex.pos_iff.mp u).1 (Complex.pos_iff.mp v).1 t _ _
    (normalized_one u) (normalized_one v) (fun x => by
      rw [normalized_scale,normalized_scale,s])).1

end Deletion

#print axioms Deletion.normalized_one
#print axioms Deletion.normalized_scale
#print axioms Deletion.Pure.split
