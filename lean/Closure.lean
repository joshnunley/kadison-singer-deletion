import Initial

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {p : ∀ i, Law (J i)} {u : ∀ i, J i → Mat ι}

omit [DecidableEq ι] in
theorem closed_order {X : Type} [TopologicalSpace X] {f g : X → Mat ι}
    (a : Continuous f) (b : Continuous g) : IsClosed {x | f x ≤ g x} := by
  simp only [Matrix.le_iff,posSemidef_iff_dotProduct_mulVec,Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_eq (b.sub a).matrix_conjTranspose (b.sub a)
  exact isClosed_iInter fun _ => isClosed_le continuous_const
    (continuous_const.dotProduct ((b.sub a).matrix_mulVec continuous_const))

omit [DecidableEq ι] in
theorem finite_limit {W : Type} [Finite W] {f : W → ℝ → Mat ι} {g : ℝ → Mat ι}
    (a : ∀ w, Continuous (f w)) (b : Continuous g)
    (s : ∀ δ, 0 < δ → ∃ w, f w δ ≤ g δ) : ∃ w, f w 0 ≤ g 0 := by
  let S := {δ | ∃ w, f w δ ≤ g δ}
  have c : IsClosed S := by
    unfold S
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun w => closed_order (a w) b
  have d : Set.Ioi (0:ℝ) ⊆ S := fun δ h => s δ h
  exact c.closure_subset (closure_mono d (by simp [closure_Ioi] : (0:ℝ) ∈ closure (Set.Ioi 0)))

end Deletion

#print axioms Deletion.closed_order
#print axioms Deletion.finite_limit
