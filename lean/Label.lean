import Selection

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq R] {U : I → Mat ι}

/-- Attach one orthogonal label to the vector space. -/
def label (j : R) : Matrix (ι × R) ι ℂ := Matrix.of fun p i => if p = (i,j) then 1 else 0

theorem disjoint_label (j k : R) :
    (label (ι:=ι) j)ᴴ * label (ι:=ι) k = if j = k then 1 else 0 := by
  ext i l
  by_cases h : j = k
  · subst k
    simp [Matrix.mul_apply,label,Matrix.one_apply,eq_comm]
  simp [Matrix.mul_apply,label,h,Ne.symm h]

theorem same_label (j : R) : (label (ι:=ι) j)ᴴ * label (ι:=ι) j = 1 := by
  simp [disjoint_label]

def place (A : Mat ι) (j : R) := label j * A * (label j)ᴴ
def get (j : R) (M : Mat (ι × R)) := (label j)ᴴ * M * label j

theorem place_pos (e : A.PosSemidef) (j : R) : (place A j).PosSemidef :=
  e.mul_mul_conjTranspose_same _

theorem place_trace (A : Mat ι) (j : R) : (place A j).trace = A.trace := by
  rw [place,trace_mul_comm,← Matrix.mul_assoc,same_label,one_mul]

theorem get_place (A : Mat ι) (j k : R) :
    get k (place A j) = if k = j then A else 0 := by
  rw [get,place,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (label j)ᴴ,
    disjoint_label,disjoint_label]
  by_cases e : k = j
  · simp [e]
  simp [e]

theorem get_mono (j : R) {M N : Mat (ι × R)} (h : M ≤ N) : get j M ≤ get j N := by
  have v := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same (label j)
  rw [Matrix.mul_sub,Matrix.sub_mul] at v
  exact Matrix.le_iff.mpr v

theorem get_one (j : R) : get (ι:=ι) j 1 = 1 := by rw [get,Matrix.mul_one,same_label]

theorem get_sum (j : R) (f : I → Mat (ι × R)) : get j (∑ i, f i) = ∑ i, get j (f i) := by
  simp only [get,Matrix.mul_sum,Matrix.sum_mul]

theorem get_add (j : R) (M N : Mat (ι × R)) : get j (M+N) = get j M + get j N := by
  rw [get,Matrix.mul_add,Matrix.add_mul]; rfl

theorem get_scale (j : R) (a : ℝ) (M : Mat (ι × R)) : get j (a • M) = a • get j M := by
  rw [get,Matrix.mul_smul,Matrix.smul_mul]; rfl

end Deletion

#print axioms Deletion.disjoint_label
#print axioms Deletion.same_label
#print axioms Deletion.place_pos
#print axioms Deletion.place_trace
#print axioms Deletion.get_place
#print axioms Deletion.get_mono
#print axioms Deletion.get_one
#print axioms Deletion.get_sum
#print axioms Deletion.get_add
#print axioms Deletion.get_scale
