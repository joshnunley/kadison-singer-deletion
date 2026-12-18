import Fill

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ}
variable [DecidableEq V] {p c : V} {T : Fork D M V I L}
variable [Nonempty M] {N : Type} [Fintype N] [Nonempty N] {ε : ℝ}

omit [Nonempty N] [Nonempty M] in
theorem padded_real (T : Fork D M V I L) (a b : ℝ) (i : I ⊕ (V × N)) (w : Option M) :
    ∃ x : V → ℝ, padded N T a b i w = outer (asComplex x) := by
  rcases i with i|⟨v,l⟩ <;> exact ⟨_,rfl⟩

omit [Nonempty N] in
theorem fill_lower [Nonempty D] (T : Fork D M V I L) (a b : ℝ)
    (w : I ⊕ (V × N) → Option M) {h : ℝ}
    (d : h*(L+1) < (Real.sqrt (Fintype.card D)*a+b)^2 * L) :
    ¬ (∑ i, padded N T a b i (w i)) ≤ h • (1 : Mat V) := by
  rw [Fintype.sum_sum_type]
  intro k
  apply tree_lower T a b (fun i => w (.inl i)) d
  refine le_trans (le_add_of_nonneg_right ?_) k
  apply sum_nonneg
  intro i _
  obtain ⟨x,r⟩ := padded_real T a b (.inr i) (w (.inr i))
  rw [r,Matrix.nonneg_iff_posSemidef]
  exact outer_pos _

/-- A finite counterexample to replacing the bound by h.
Each item has m+1 equiprobable labels of equal trace within that item. -/
def Hard (M : Type) [Fintype M] [Nonempty M] (ε h : ℝ) :=
  ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (_ : Nonempty V) (_ : DecidableEq V)
    (u : I → Option M → Mat V),
    (∀ i w, ∃ x : V → ℝ, u i w = outer (asComplex x)) ∧
    (∑ i, (uniform (Option M)).mean (u i)) = 1 ∧
    (∀ i, ((uniform (Option M)).mean (u i)).rank ≤ Fintype.card M+1) ∧
    (∀ i, ((uniform (Option M)).mean (u i)).trace.re ≤ ε) ∧
    (∀ i w, (u i w).trace.re = ((uniform (Option M)).mean (u i)).trace.re) ∧
    ∀ w : I → Option M, ¬ (∑ i, u i (w i)) ≤ h • (1 : Mat V)

theorem hard_tree (D M N : Type) [Fintype D] [Nonempty D] [Fintype M] [Nonempty M]
    [Fintype N] [Nonempty N] (L : ℕ) (a b : ℝ) {h : ℝ}
    (g : Fintype.card D * a^2 + b^2 / Fintype.card M ≤ 1)
    (e : a^2+b^2 ≤ ε) (k : 1/(Fintype.card N:ℝ) ≤ ε)
    (d : h*(L+1) < (Real.sqrt (Fintype.card D)*a+b)^2 * L) :
    Hard M ε h := by
  obtain ⟨V,I,fv,fi,⟨T⟩⟩ := levels D M L
  exact ⟨V,I ⊕ (V × N),fv,inferInstance,⟨T.root⟩,inferInstance,padded N T a b,
    padded_real T a b,exact_fill N T g,fun i => fill_rank i,
    fun i => fill_trace g e k i,fun i w => fill_equal i w,fun w => fill_lower T a b w d⟩

end Deletion

#print axioms Deletion.padded_real
#print axioms Deletion.fill_lower
#print axioms Deletion.hard_tree
