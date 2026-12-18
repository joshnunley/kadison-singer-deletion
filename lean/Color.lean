import Split

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder
variable {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : HilbertBasis κ ℂ E} {T : E →L[ℂ] E} {ε : ℝ} {F : Finset κ}
variable {R : Type} [DecidableEq R] {w : κ → R} {j : R}

def bit (w : κ → R) (j : R) (i : κ) : ℂ := if j = w i then 1 else 0

theorem bit_bound (w : κ → R) (j : R) (i : κ) : ‖bit w j i‖ ≤ 1 := by
  unfold bit
  split <;> simp

def block (b : HilbertBasis κ ℂ E) (w : κ → R) (j : R) : diagonal b :=
  ⟨multiplier b (bit w j) 1 (bit_bound w j),_,multiplier_acts _ _ _ _⟩

theorem block_acts (b : HilbertBasis κ ℂ E) (w : κ → R) (j : R) :
    Acts b (block b w j).val (bit w j) := multiplier_acts _ _ _ _

theorem block_supported (b : HilbertBasis κ ℂ E) (w : κ → R) (j : R) (x : E) :
    Supported b w j ((block b w j).val x) := by
  intro i h
  by_contra e
  rw [block_acts] at h
  simp [bit,e] at h

theorem block_pos (b : HilbertBasis κ ℂ E) (w : κ → R) (j : R) :
    0 ≤ block b w j := by
  apply (block_acts b w j).positive
  intro i
  unfold bit
  split <;> simp

theorem outside_pos (b : HilbertBasis κ ℂ E) (w : κ → R) (j : R) :
    0 ≤ 1 - block b w j := by
  have h : Acts b (1-(block b w j).val) (fun i => 1-bit w j i) := by
    intro x i
    rw [sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,one_apply_eq_self,block_acts,sub_mul,one_mul]
  apply h.positive
  intro i
  unfold bit
  split <;> simp

theorem block_sq (b : HilbertBasis κ ℂ E) (w : κ → R) (j : R) :
    block b w j * block b w j = block b w j := by
  have p := block_acts b w j
  apply Subtype.ext
  apply (p.mul p).unique
  rwa [show (fun i => bit w j i * bit w j i) = bit w j by
    funext i; unfold bit; split <;> simp]

theorem block_sum [Fintype R] (b : HilbertBasis κ ℂ E) (w : κ → R) :
    ∑ j, block b w j = 1 := by
  apply Subtype.ext
  change (diagonal b).val (∑ j, block b w j) = 1
  rw [map_sum]
  apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
  rintro _ ⟨i,rfl⟩
  simp only [_root_.sum_apply,Subalgebra.val_apply,
    (block_acts b w _).on_basis,one_apply_eq_self]
  simp [bit,ite_smul]

theorem Pure.choose_block [CompleteSpace E] [Fintype R] {φ : diagonal b →ₚ[ℂ] ℂ}
    (p : Pure φ) (w : κ → R) : ∃ j, φ (block b w j) = 1 := by
  by_contra! e
  have z (j) := (p.projection (block_pos b w j) (outside_pos b w j) (block_sq b w j)).resolve_right (e j)
  have k := p.1
  rw [← block_sum b w,map_sum] at k
  simp [z] at k

end Deletion

#print axioms Deletion.bit_bound
#print axioms Deletion.block_acts
#print axioms Deletion.block_supported
#print axioms Deletion.block_pos
#print axioms Deletion.outside_pos
#print axioms Deletion.block_sq
#print axioms Deletion.block_sum
#print axioms Deletion.Pure.choose_block
