import Label

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq R] {U : I → Mat ι}

theorem get_mean (p : Law R) (A : Mat ι) (k : R) :
    get k (p.mean (place A)) = p.w k • A := by
  simp only [Law.mean,get_sum,get_scale,get_place,smul_ite,smul_zero]
  simp

theorem mean_trace (p : Law R) (A : Mat ι) : (p.mean (place A)).trace = A.trace := by
  simp only [Law.mean,trace_sum,trace_smul,place_trace,← sum_smul,p.total,one_smul]

variable [Nonempty ι] [Nonempty R] {a b ε : ℝ}

/-- Prescribed probabilities may depend on the item. Each block retains its
own matrix of means. -/
theorem allocate (e : ∀ i, (U i).PosSemidef) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i, (U i).trace.re ≤ a*b) (p : I → Law R) :
    ∃ w : I → R, ∀ j, (∑ i, if j = w i then U i else 0) ≤
       (a*(1+b)) • (1 : Mat ι) + (1+b) • ∑ i, (p i).w j • U i := by
  obtain ⟨w,v⟩ := choose_sum (J:=fun _ : I => R) (u:=fun i => place (U i)) (p:=p)
    (fun i j => place_pos (e i) j) ha hb (fun i => by rw [means,mean_trace]; exact h i)
  refine ⟨w,fun j => ?_⟩
  have k := get_mono j v
  simp only [takeAt,get_sum,get_place,get_add,get_scale,get_one,means,get_mean] at k
  exact k

def uniform (R : Type) [Fintype R] [Nonempty R] : Law R where
  w _ := (Fintype.card R : ℝ)⁻¹
  pos _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

theorem uniform_bound (R : Type) [Fintype R] [Nonempty R] [DecidableEq R]
    (e : ∀ i, (U i).PosSemidef) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i, (U i).trace.re ≤ a*b) (s : ∑ i, U i ≤ 1) :
    ∃ w : I → R, ∀ j, (∑ i, if j = w i then U i else 0) ≤
       ((a+(Fintype.card R : ℝ)⁻¹)*(1+b)) • (1 : Mat ι) := by
  obtain ⟨w,v⟩ := allocate e ha hb h (fun _ => uniform R)
  refine ⟨w,fun j => ?_⟩
  specialize v j
  simp only [uniform,← Finset.smul_sum] at v
  have k := smul_le_smul_of_nonneg_left s (by positivity : (0:ℝ) ≤ (Fintype.card R:ℝ)⁻¹)
  refine (v.trans (add_le_add_right (smul_le_smul_of_nonneg_left k (by positivity)) _)).trans_eq ?_
  rw [smul_smul,← add_smul]
  congr 1
  ring

end Deletion

#print axioms Deletion.get_mean
#print axioms Deletion.mean_trace
#print axioms Deletion.allocate
#print axioms Deletion.uniform_bound
