import Choose

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}

theorem top_insert (d : Fintype.card ι = n+1) (u : PositiveList L) (a : A.PosDef) (H : Mat ι) :
    insertDir (base H) (addList L deltaForm) (vec A) = A.det*(A⁻¹*(H-L.sum)).trace := by
  induction L generalizing H with
  | nil =>
    rw [add_nil,List.sum_nil,sub_zero]
    exact det_ray a (vec A) (base H) rfl
  | cons B L ih =>
    have v : PositiveList L := fun C k => u C (List.mem_cons_of_mem _ k)
    rw [add_cons,((start d).run v).slots.second_step,ih v,List.sum_cons,sub_add_eq_sub_sub]

theorem test_ray {b c : ℝ} (h : ∀ t : ℝ, 0 < t → 0 ≤ b+t*c) : 0 ≤ c := by
  by_contra! k
  have e := h ((|b|+1)/(-c)) (div_pos (by positivity) (neg_pos.mpr k))
  rw [div_neg,neg_mul,div_mul_cancel₀ _ k.ne] at e
  linarith [le_abs_self b]

theorem test_trace (m : H.IsHermitian)
    (h : ∀ A : Mat ι, A.PosDef → 0 ≤ (A⁻¹*H).trace.re) : H.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨m,fun x =>
    Complex.nonneg_iff.mpr ⟨test_ray (b:=H.trace.re) ?_,(form_real m x).symm⟩⟩
  intro t ht
  have u := PosDef.one.add_posSemidef ((posSemidef_vecMulVec_self_star x).smul ht.le)
  have g := h _ u.inv
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp u.isUnit),add_mul,one_mul,
    Matrix.smul_mul,trace_add,trace_smul,vecMulVec_mul,trace_vecMulVec,dotProduct_comm,
    ← dotProduct_mulVec,Complex.real_smul,Complex.add_re,Complex.re_ofReal_mul] at g
  exact g

/-- Reading the subleading coefficient along every ray recovers the matrix order. -/
theorem read_bound (d : Fintype.card ι = n+1) (u : PositiveList L) (m : H.IsHermitian)
    (h : Above (addList L deltaForm) H) : L.sum ≤ H := by
  refine Matrix.le_iff.mpr (test_trace (m.sub u.sum.isHermitian) ?_)
  intro A a
  have s := (start d).run u
  have g := (s.negative m h a).coefficients (by rw [s.slots.constant]; exact h.1) n
  have v := s.slots.second (base H) (vec A) (Nat.succ_ne_zero n)
  rw [Nat.add_sub_cancel] at v
  obtain ⟨e,k⟩ := Complex.pos_iff.mp a.det_pos
  rw [sectionPoly,v,top_insert d u a,Complex.mul_re,← k,zero_mul,sub_zero] at g
  exact nonneg_of_mul_nonneg_right g e

end Deletion

#print axioms Deletion.top_insert
#print axioms Deletion.test_ray
#print axioms Deletion.test_trace
#print axioms Deletion.read_bound
