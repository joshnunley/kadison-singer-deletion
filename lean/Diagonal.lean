import Multiplier

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder
variable {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : HilbertBasis κ ℂ E} {T : E →L[ℂ] E} {ε : ℝ} {F : Finset κ}
variable {f g : κ → ℂ} {a : ℝ}

def entry (b : HilbertBasis κ ℂ E) (T : Op E) (i : κ) := ⟪b i,T (b i)⟫_ℂ

theorem Acts.entry_eq (p : Acts b T f) : entry b T = f := by
  funext i
  have v := p (b i) i
  simpa [entry,HilbertBasis.repr_apply_apply,b.orthonormal.1 i] using v

theorem Acts.on_basis (p : Acts b T f) (i : κ) : T (b i) = f i • b i := by
  apply coord_ext b
  intro j
  rw [p,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,HilbertBasis.repr_apply_apply,
    orthonormal_iff_ite.mp b.orthonormal]
  split
  · subst j; rfl
  simp

theorem acts_id (b : HilbertBasis κ ℂ E) : Acts b 1 (fun _ => 1) := by
  intro x i
  rw [one_apply_eq_self,one_mul]

theorem Acts.add {S : Op E} (p : Acts b T f) (q : Acts b S g) :
    Acts b (T+S) (fun i => f i + g i) := by
  intro x i
  rw [add_apply,map_add,lp.coeFn_add,Pi.add_apply,p,q,add_mul]

theorem Acts.mul {S : Op E} (p : Acts b T f) (q : Acts b S g) :
    Acts b (T*S) (fun i => f i * g i) := by
  intro x i
  rw [mul_apply_eq_comp,p,q,mul_assoc]

theorem Acts.scale (p : Acts b T f) (c : ℂ) : Acts b (c • T) (fun i => c * f i) := by
  intro x i
  rw [smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,p,mul_assoc,smul_eq_mul]

def diagonal (b : HilbertBasis κ ℂ E) : Subalgebra ℂ (Op E) where
  carrier := {T | ∃ f, Acts b T f}
  mul_mem' := by
    rintro _ _ ⟨_,p⟩ ⟨_,q⟩
    exact ⟨_,p.mul q⟩
  add_mem' := by
    rintro _ _ ⟨_,p⟩ ⟨_,q⟩
    exact ⟨_,p.add q⟩
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_,(acts_id b).scale c⟩

theorem diag_acts (D : diagonal b) : Acts b D.val (entry b D.val) := by
  obtain ⟨f,h⟩ := D.property
  rw [h.entry_eq]
  exact h

theorem diag_ext {D H : diagonal b} (e : entry b D.val = entry b H.val) : D = H :=
  Subtype.ext ((diag_acts D).unique (e.symm ▸ diag_acts H))

end Deletion

#print axioms Deletion.Acts.entry_eq
#print axioms Deletion.Acts.on_basis
#print axioms Deletion.acts_id
#print axioms Deletion.Acts.add
#print axioms Deletion.Acts.mul
#print axioms Deletion.Acts.scale
#print axioms Deletion.diag_acts
#print axioms Deletion.diag_ext
