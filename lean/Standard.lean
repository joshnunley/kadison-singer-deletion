import KadisonSinger

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder
variable {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : HilbertBasis κ ℂ E} {T : E →L[ℂ] E} {ε : ℝ} {F : Finset κ}

/-- The algebra used by the statement consists of exactly the operators
whose matrix in the named Hilbert basis is diagonal. -/
theorem diagonal_iff (b : HilbertBasis κ ℂ E) (T : Op E) :
    T ∈ diagonal b ↔ ∀ i, ∃ c : ℂ, T (b i) = c • b i := by
  constructor
  · rintro ⟨f,h⟩ i
    exact ⟨f i,h.on_basis i⟩
  intro h
  have k : T = (dropOff b T).val := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,e⟩ := h i
    rw [(drop_acts b T).on_basis,entry,e,inner_smul_right,inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 i]
    simp
  exact k.symm ▸ (dropOff b T).property

/-- Every bounded sequence is the full diagonal of an element. -/
theorem realizes (b : HilbertBasis κ ℂ E) (f : κ → ℂ) (a : ℝ) (h : ∀ i, ‖f i‖ ≤ a) :
    ∃! D : diagonal b, entry b D.val = f := by
  have t := multiplier_acts b f a h
  exact ⟨⟨_,f,t⟩,t.entry_eq,fun D e => diag_ext (e.trans t.entry_eq.symm)⟩

abbrev SeqSpace := lp (fun _ : ℕ => ℂ) 2

def standard : HilbertBasis ℕ ℂ SeqSpace := ⟨LinearIsometryEquiv.refl ℂ _⟩

theorem standard_extension (φ : diagonal standard →ₚ[ℂ] ℂ) (p : Pure φ) :
    (∃! ψ : Op SeqSpace →ₚ[ℂ] ℂ, ψ 1 = 1 ∧
      ∀ D : diagonal standard, ψ D.val = φ D) ∧ Pure (canonical φ) :=
  kadison_singer standard φ p

end Deletion

#print axioms Deletion.diagonal_iff
#print axioms Deletion.realizes
#print axioms Deletion.standard_extension
