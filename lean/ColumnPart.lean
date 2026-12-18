import Gram

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {R : Type} [DecidableEq R] {w : ι → R} {j : R} {ε : ℝ}

def OnBlock (w : ι → R) (j : R) (x : ι → ℂ) := ∀ i, x i ≠ 0 → j = w i

def keep (A : Mat ι) (w : ι → R) (j : R) : Mat ι :=
  Matrix.of fun i k => if j = w k then A i k else 0

omit [Fintype ι] [DecidableEq ι] in
theorem keep_col (A : Mat ι) (w : ι → R) (j : R) (i : ι) :
    outer ((keep A w j).col i) = if j = w i then outer (A.col i) else 0 := by
  ext a b
  by_cases h : j = w i
  · simp [outer,vecMulVec,keep,col,h]
  simp [outer,vecMulVec,keep,col,h]

omit [DecidableEq ι] in
theorem keep_mul (A : Mat ι) (e : OnBlock w j x) :
    keep A w j *ᵥ x = A *ᵥ x := by
  funext i
  apply sum_congr rfl
  intro k _
  by_cases m : x k = 0
  · simp [m]
  simp [keep,e _ m]

omit [DecidableEq ι] in
theorem column_restrict (A : Mat ι) (e : OnBlock w j x) :
    form ((keep A w j)ᴴ * keep A w j) x = form (Aᴴ*A) x := by
  rw [gram_form,gram_form,keep_mul A e]

theorem quota_pos (R : Type) [Fintype R] [Nonempty R] (ε : ℝ) : 0 < quota R ε := by
  unfold quota
  positivity

/-- Upper paving of a positive contraction, in the original coordinates. -/
theorem upper_partition [Nonempty ι] (R : Type) [Fintype R] [DecidableEq R] [Nonempty R]
    (h : 0 ≤ A) (b : A ≤ 1) (he : 0 ≤ ε) (e : ∀ i, (A i i).re ≤ ε) :
    ∃ w : ι → R, ∀ j x, OnBlock w j x →
      (form A x).re ≤ quota R ε * (form 1 x).re := by
  obtain ⟨V,d,g⟩ := factor h
  obtain ⟨w,p⟩ := partition (U:=fun i => outer (V.col i)) R (fun _ => outer_pos _) he
    (fun i => by rw [column_trace,g]; exact e i) (by rw [columns,d]; exact b)
  refine ⟨w,fun j x m => ?_⟩
  have z : keep V w j * (keep V w j)ᴴ ≤ quota R ε • (1 : Mat ι) := by
    rw [← columns]
    simp only [keep_col]
    exact p j
  have v := form_le (dual_gram (quota_pos R ε) z) x
  rwa [column_restrict V m,g,real_form] at v

end Deletion

#print axioms Deletion.keep_col
#print axioms Deletion.keep_mul
#print axioms Deletion.column_restrict
#print axioms Deletion.quota_pos
#print axioms Deletion.upper_partition
