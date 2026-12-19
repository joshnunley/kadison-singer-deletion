import Selector
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Mat ι}
    {f : Mat ι × ℂ → ℂ} {n : ℕ} {t : ℝ}
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {p : ∀ i, Law (J i)} {u : ∀ i, J i → Mat ι}

theorem outer_line (h : H.det ≠ 0) (x : ι → ℂ) (z : ℂ) :
    (H + z • outer x).det =
      H.det * (1 + z * (star x ⬝ᵥ (H⁻¹ *ᵥ x))) := by
  rw [show H + z • outer x = H * (1 + z • (H⁻¹ * outer x)) by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mul]]
  rw [det_mul,outer,mul_vecMulVec,← smul_vecMulVec,vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,smul_eq_mul]

theorem outer_unit (h : H.det ≠ 0) (x : ι → ℂ) :
    read (advance (outer x) deltaForm) H = (H - outer x).det := by
  have e : ray deltaForm (base H) (vec (outer x)) =
      C H.det * (1 + X * C (star x ⬝ᵥ (H⁻¹ *ᵥ x))) := by
    apply ray_unique
    intro z
    change _ = (H + z • outer x).det
    rw [outer_line h,eval_mul,eval_C,eval_add,eval_one,eval_mul,eval_X,eval_C]
  have g := outer_line h x (-1)
  rw [neg_one_smul,← sub_eq_add_neg] at g
  rw [read_step,g]
  change H.det - (ray deltaForm (base H) (vec (outer x))).coeff 1 = _
  rw [e,coeff_C_mul,coeff_add,coeff_X_mul]
  simp [coeff_one]
  ring

/-- The singular case follows by polynomial identity in a scalar translation. -/
theorem outer_read (d : Fintype.card ι = n+1) (H : Mat ι) (x : ι → ℂ) :
    read (advance (outer x) deltaForm) H = (H - outer x).det := by
  have s := start d
  have a := s.next (outer_pos x)
  have v : sectionPoly deltaForm H 1 ≠ 0 := by
    intro z
    unfold sectionPoly at z
    have u := s.slots.top (base H) (vec 1)
    rw [z,coeff_zero,s.head,det_one] at u
    exact zero_ne_one u
  have e : sectionPoly (advance (outer x) deltaForm) H 1 =
      sectionPoly deltaForm (H - outer x) 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (finite_setOfPred_isRoot v).infinite_compl.mono ?_
    intro z hz
    change (sectionPoly deltaForm H 1).eval z ≠ 0 at hz
    rw [s.slots.section_eval] at hz
    change (sectionPoly _ _ _).eval z = (sectionPoly _ _ _).eval z
    rw [a.slots.section_eval,s.slots.section_eval,sub_add_eq_add_sub]
    exact outer_unit hz x
  rw [← a.slots.constant H 1,e,s.slots.constant]
  rfl

theorem list_outer_read (d : Fintype.card ι = n+1) (L : List (Mat ι))
    (r : ∀ A ∈ L, ∃ x : ι → ℂ, A = outer x) (H : Mat ι) :
    read (addList L deltaForm) H = (H - L.sum).det := by
  induction L generalizing H with
  | nil => rw [add_nil,List.sum_nil,sub_zero]; rfl
  | cons A L ih =>
    obtain ⟨x,rfl⟩ := r A (List.mem_cons_self ..)
    have y := fun B h => r B (List.mem_cons_of_mem _ h)
    have s := start d
    have a := s.run (L:=L) (by
      intro B h
      obtain ⟨v,rfl⟩ := y B h
      exact outer_pos _)
    have e : sectionPoly (addList L deltaForm) H (outer x) =
        sectionPoly deltaForm (H - L.sum) (outer x) := by
      apply Polynomial.funext
      intro z
      rw [a.slots.section_eval,s.slots.section_eval,ih y,sub_add_eq_add_sub]
      rfl
    have q := congrArg (fun p : ℂ[X] => (derivative p).eval 0) e
    simp only [a.slots.first,s.slots.first] at q
    rw [add_cons,read_step,q,ih y,List.sum_cons,add_comm (outer x),← sub_sub]
    have v := outer_read d (H - L.sum) x
    rw [read_step] at v
    exact v

end Deletion

#print axioms Deletion.outer_line
#print axioms Deletion.outer_unit
#print axioms Deletion.outer_read
#print axioms Deletion.list_outer_read
