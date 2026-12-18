import Simultaneous

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder
variable {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : HilbertBasis κ ℂ E} {T : E →L[ℂ] E} {ε : ℝ} {F : Finset κ}

def Supported {R : Type} (b : HilbertBasis κ ℂ E) (w : κ → R) (j : R) (x : E) :=
  ∀ i, b.repr x i ≠ 0 → j = w i

theorem partial_coeff (b : HilbertBasis κ ℂ E) (x : E) (F : Finset κ) (k : κ) :
    b.repr (∑ i ∈ F, b.repr x i • b i) k =
      if k ∈ F then b.repr x k else 0 := by
  rw [HilbertBasis.repr_apply_apply]
  simp [HilbertBasis.repr_apply_apply,inner_sum,inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal]

theorem fits_all {w : κ → Colors ε} (p : ∀ F, Fits b T ε F w)
    {j : Colors ε} {x : E} (m : Supported b w j x) :
    |(⟪x,T x⟫_ℂ).re| ≤ ε * ‖x‖^2 := by
  let y (F : Finset κ) := ∑ i ∈ F, b.repr x i • b i
  have l : Tendsto y atTop (𝓝 x) := b.hasSum_repr x
  have a := l.inner (𝕜:=ℂ) (T.continuous.continuousAt.tendsto.comp l)
  have c := (Complex.continuous_re.continuousAt.tendsto.comp a).abs
  refine le_of_tendsto_of_tendsto' c (tendsto_const_nhds.mul (l.norm.pow 2)) (fun F => ?_)
  apply p F j (y F)
  intro i hi
  unfold y at hi
  rw [partial_coeff] at hi
  split at hi
  · exact ⟨by assumption,m i hi⟩
  exact False.elim (hi rfl)

/-- Paving on a Hilbert basis of arbitrary cardinality. -/
theorem infinite_paving (h : 0 < ε) (s : ε ≤ 1) (l : -1 ≤ T) (r : T ≤ 1)
    (z : ∀ i, ⟪b i,T (b i)⟫_ℂ = 0) :
    ∃ w : κ → Colors ε, ∀ j x, Supported b w j x → |(⟪x,T x⟫_ℂ).re| ≤ ε * ‖x‖^2 := by
  have v : ∃ w, ∀ F, Fits b T ε F w := by
    refine consistent (Fits b T ε) ?_ ?_ (fits_some h s l r z)
    · intro F G d w p j x m
      exact p j x fun i a => ⟨d (m i a).1,(m i a).2⟩
    intro F v w d p j x m
    exact p j x fun i a => ⟨(m i a).1,(m i a).2.trans (d i (m i a).1).symm⟩
  obtain ⟨w,p⟩ := v
  exact ⟨w,fun _ _ m => fits_all p m⟩

end Deletion

#print axioms Deletion.partial_coeff
#print axioms Deletion.fits_all
#print axioms Deletion.infinite_paving
