import Vanishing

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

def canonical {b : HilbertBasis κ ℂ E} (φ : diagonal b →ₚ[ℂ] ℂ) : Op E →ₚ[ℂ] ℂ :=
  φ.comp (expect b)

theorem canonical_extends (φ : diagonal b →ₚ[ℂ] ℂ) : Extends φ (canonical φ) :=
  fun D => congrArg φ (drop_diag D)

theorem Extends.unique (e : Extends φ ψ) (p : Pure φ) : ψ = canonical φ := by
  apply PositiveLinearMap.ext
  intro S
  have z (i) : entry b (S-(dropOff b S).val) i = 0 := by
    rw [entry,sub_apply,inner_sub_right,sub_eq_zero]
    exact congrFun (drop_entry b S).symm i
  have h := e.vanish p z
  rw [map_sub,e _,sub_eq_zero] at h
  exact h

def restrictTo (b : HilbertBasis κ ℂ E) (ψ : Op E →ₚ[ℂ] ℂ) : diagonal b →ₚ[ℂ] ℂ :=
  ψ.comp (PositiveLinearMap.mk₀ (diagonal b).val.toLinearMap (fun _ h => h))

theorem canonical_pure (p : Pure φ) : Pure (canonical φ) := by
  have v := canonical_extends φ
  refine ⟨v.unit p.1,?_⟩
  intro a c ha hc h α β u t s
  have k : ∀ D, φ D = (a:ℂ)*restrictTo b α D + (c:ℂ)*restrictTo b β D :=
    fun D => (v D).symm.trans (s D.val)
  obtain ⟨i,j⟩ := p.2 a c ha hc h (restrictTo b α) (restrictTo b β) u t k
  have y : Extends φ α := fun D => DFunLike.congr_fun i D
  have z : Extends φ β := fun D => DFunLike.congr_fun j D
  exact ⟨y.unique p,z.unique p⟩

/-- Kadison–Singer on a complex Hilbert space with any prescribed Hilbert basis.
There is a unique state extension, and it is pure. -/
theorem kadison_singer (b : HilbertBasis κ ℂ E) (φ : diagonal b →ₚ[ℂ] ℂ) (p : Pure φ) :
    (∃! ψ : Op E →ₚ[ℂ] ℂ, ψ 1 = 1 ∧ Extends φ ψ) ∧ Pure (canonical φ) := by
  have e := canonical_extends φ
  exact ⟨⟨canonical φ,⟨e.unit p.1,e⟩,fun _ d => d.2.unique p⟩,canonical_pure p⟩

end Deletion

#print axioms Deletion.canonical_extends
#print axioms Deletion.Extends.unique
#print axioms Deletion.canonical_pure
#print axioms Deletion.kadison_singer
