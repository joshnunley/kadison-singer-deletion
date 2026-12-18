import Sparsity
import Gram

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ}
variable [DecidableEq V] {p c : V} {T : Fork D M V I L}

def treePlay (T : Fork D M V I L) (a b : ℝ) (i : I) := play (T.parent i) (T.child i) a b

omit [DecidableEq V] in
theorem form_sum (A : I → Mat V) (x : V → ℂ) :
    (form (∑ i, A i) x).re = ∑ i, (form (A i) x).re := by
  simp only [form,Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum]

variable [Nonempty M]

theorem item_energy (T : Fork D M V I L) (a b : ℝ) (i : I) (w : Option M) (x : V → ℝ)
    (e : ∀ j, x (T.child i j) = stepWeight D w j * x (T.parent i)) :
    (form (treePlay T a b i w) (asComplex x)).re =
      (a+b/Real.sqrt (Fintype.card D))^2 * x (T.parent i)^2 := by
  rw [treePlay,play,real_eval,atom_apply,← mul_pow]
  congr 1
  simp only [proj,e,stepWeight,← mul_assoc,← mul_div_assoc,← sq,← Finset.sum_mul,
    ← Finset.sum_div,mass]
  ring

theorem tree_energy [Nonempty D] (T : Fork D M V I L) (a b : ℝ) (w : I → Option M) :
    ∃ x : V → ℂ, (form 1 x).re = L+1 ∧
      (form (∑ i, treePlay T a b i (w i)) x).re =
        (Real.sqrt (Fintype.card D)*a+b)^2 * L := by
  obtain ⟨x,_,m,p,e⟩ := T.test w
  refine ⟨asComplex x,(real_norm x).trans m,?_⟩
  rw [form_sum,Finset.sum_congr rfl (fun i _ => item_energy T a b i (w i) x (e i)),← mul_sum,p]
  have k : 0 < Real.sqrt (Fintype.card D) := by positivity
  rw [← mul_assoc,← Real.sq_sqrt (by positivity : (0:ℝ) ≤ Fintype.card D),
    Real.sqrt_sq k.le,← mul_pow,add_mul,div_mul_cancel₀ _ k.ne',mul_comm a]

theorem tree_lower [Nonempty D] (T : Fork D M V I L) (a b : ℝ) (w : I → Option M)
    {h : ℝ} (d : h*(L+1) < (Real.sqrt (Fintype.card D)*a+b)^2 * L) :
    ¬ (∑ i, treePlay T a b i (w i)) ≤ h • (1 : Mat V) := by
  obtain ⟨x,m,e⟩ := tree_energy T a b w
  intro h'
  have r := form_le h' x
  rw [e,real_form,m] at r
  exact d.not_ge r

end Deletion

#print axioms Deletion.form_sum
#print axioms Deletion.item_energy
#print axioms Deletion.tree_energy
#print axioms Deletion.tree_lower
