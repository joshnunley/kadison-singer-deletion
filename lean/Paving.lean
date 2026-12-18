import ColumnPart

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {R : Type} [DecidableEq R] {w : ι → R} {j : R} {ε : ℝ}

theorem one_sided [Nonempty ι] (R : Type) [Fintype R] [DecidableEq R] [Nonempty R]
    (l : -1 ≤ A) (r : A ≤ 1) (z : ∀ i, A i i = 0) :
    ∃ w : ι → R, ∀ j x, OnBlock w j x →
      (form A x).re ≤ (2*quota R (1/2)-1) * (form 1 x).re := by
  let B := (1/2:ℝ) • (1 + A)
  have d : 0 ≤ B := smul_nonneg (by norm_num) (neg_le_iff_add_nonneg'.mp l)
  have k : B ≤ 1 := by
    refine (smul_le_smul_of_nonneg_left (add_le_add_right r 1) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
    rw [← two_smul ℝ (1 : Mat ι),smul_smul]
    norm_num
  have e (i : ι) : (B i i).re ≤ 1/2 := by
    simp [B,z i,Complex.real_smul]
  obtain ⟨w,v⟩ := upper_partition R d k (by norm_num) e
  refine ⟨w,fun j x m => ?_⟩
  specialize v j x m
  unfold B at v
  rw [real_form,show form (1+A) x = form 1 x + form A x by
    simp only [form,add_mulVec,dotProduct_add],Complex.add_re] at v
  linarith

theorem both_sides [Nonempty ι] (R : Type) [Fintype R] [DecidableEq R] [Nonempty R]
    (l : -1 ≤ A) (r : A ≤ 1) (z : ∀ i, A i i = 0) :
    ∃ w : ι → R × R, ∀ j x, OnBlock w j x →
      |(form A x).re| ≤ (2*quota R (1/2)-1) * (form 1 x).re := by
  obtain ⟨v,h⟩ := one_sided R l r z
  obtain ⟨u,g⟩ := one_sided (A:=-A) R (neg_le_neg r) (neg_le.mp l) (by simp [z])
  refine ⟨fun i => (v i,u i),fun j x e => abs_le.mpr ⟨?_,h _ x (fun i p => congrArg Prod.fst (e i p))⟩⟩
  have b := g j.2 x (fun i p => congrArg Prod.snd (e i p))
  rw [show form (-A) x = -form A x by rw [form,Matrix.neg_mulVec,dotProduct_neg]; rfl,Complex.neg_re] at b
  exact neg_le.mp b

theorem paving_arith {p : ℝ} (hp : 0 ≤ p) (he : 0 < ε) (k : ε ≤ 1)
    (s : p ≤ ε^2/12) :
    2*(Real.sqrt (1/2) + Real.sqrt p)^2-1 ≤ ε := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  have b := Real.sq_sqrt hp
  have d : (4*Real.sqrt (1/2)*Real.sqrt p)^2 ≤ (5*ε/6)^2 := by
    rw [mul_pow,mul_pow,a,b]
    nlinarith
  have v : 4*Real.sqrt (1/2)*Real.sqrt p ≤ 5*ε/6 := by nlinarith
  nlinarith

end Deletion

#print axioms Deletion.one_sided
#print axioms Deletion.both_sides
#print axioms Deletion.paving_arith
