import TreeForm

noncomputable section
open scoped Classical
open Finset Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
namespace Deletion

variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ} {T : Fork D M V I L}

variable [DecidableEq V] [Nonempty M] {N : Type} [Fintype N] [Nonempty N]

def basisChange (C : (V → ℝ) → (V → ℝ)) : Mat V :=
  Matrix.of fun i j => (C (Pi.single j 1) i : ℂ)

theorem basis_entry (C : (V → ℝ) → (V → ℝ)) (A : Mat V) (i j : V) :
    ((basisChange C)ᴴ * A * basisChange C) i j =
      bil A (C (Pi.single i 1)) (C (Pi.single j 1)) := by
  rw [Matrix.mul_assoc]
  simp only [bil,Matrix.mul_apply,conjTranspose_apply,basisChange,of_apply,mulVec,
    dotProduct,asComplex,Pi.star_apply]

theorem bil_entry (A : Mat V) (i j : V) :
    bil A (Pi.single i 1) (Pi.single j 1) = A i j := by
  have e (v : V) : asComplex (Pi.single v 1) = Pi.single v 1 := by
    ext u
    by_cases h : u = v <;> simp [asComplex,h]
  simp [bil,e]

theorem basis_unit (C : (V → ℝ) → (V → ℝ)) (e : ∀ x y, C x ⬝ᵥ C y = x ⬝ᵥ y) :
    (basisChange C)ᴴ * basisChange C = 1 := by
  ext i j
  rw [← Matrix.mul_one (basisChange C)ᴴ,basis_entry,← bil_entry 1 i j]
  have t (x y : V → ℝ) : bil 1 x y = ↑(x ⬝ᵥ y) := by simp [bil,dotProduct,asComplex]
  rw [t,t,e]

def treeMatrix (N : Type) [Fintype N] (T : Fork D M V I L) (a b : ℝ)
    (w : I ⊕ (V × N) → Option M) := ∑ i, padded N T a b i (w i)

theorem Coherent.conjugate (h : Coherent T) (g : Fintype.card D * a^2 + b^2 / Fintype.card M ≤ 1)
    (w : I ⊕ (V × N) → Option M) :
    ∃ Q : Mat V, (∀ i j, (Q i j).im = 0) ∧ Qᴴ * Q = 1 ∧
      Qᴴ * treeMatrix N T a b (fun _ => none) * Q = treeMatrix N T a b w := by
  obtain ⟨C,_,e,k⟩ := h (fun i => w (.inl i))
  refine ⟨basisChange C,fun _ _ => rfl,basis_unit C e,?_⟩
  ext i j
  rw [basis_entry,← bil_entry (treeMatrix N T a b w) i j,treeMatrix,treeMatrix,
    bil_tree T a b g,bil_tree T a b g,e,k]

theorem Coherent.isospectral (h : Coherent T)
    (g : Fintype.card D * a^2 + b^2 / Fintype.card M ≤ 1)
    (w : I ⊕ (V × N) → Option M) (z : ℂ) :
    (z • (1 : Mat V) - treeMatrix N T a b w).det =
      (z • (1 : Mat V) - treeMatrix N T a b (fun _ => none)).det := by
  obtain ⟨Q,_,u,v⟩ := h.conjugate g w
  have d (A : Mat V) : (Qᴴ * A * Q).det = A.det := by
    rw [det_mul,det_mul,mul_right_comm,← det_mul,u,det_one,one_mul]
  conv_rhs => rw [← d]
  rw [Matrix.mul_sub,Matrix.sub_mul,v,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,u]

end Deletion

#print axioms Deletion.basis_entry
#print axioms Deletion.bil_entry
#print axioms Deletion.basis_unit
#print axioms Deletion.Coherent.conjugate
#print axioms Deletion.Coherent.isospectral
