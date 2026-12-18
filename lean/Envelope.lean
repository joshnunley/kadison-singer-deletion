import Schedule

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
variable [Fintype I] [Nonempty ι] {a b ε : ℝ}
variable {τ : I → ℝ}

theorem rank_envelope {k : I → ℕ} (m : H.PosDef) (e : ∀ i j, (u i j).PosSemidef)
    (g : ∀ i, Step (k i) (τ i)) (r : ∀ i, (means p u i).rank ≤ k i + 1)
    (b : ∀ i, Fee (k i) (τ i) (H⁻¹ * means p u i).trace.re) :
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ H + ∑ i, τ i • means p u i := by
  apply schedule m e
  intro i
  have v := (p i).semidefinite (e i)
  exact ⟨_,g i,v,by rw [det_rate m]; exact b i,start_tail m v (r i)⟩

omit [Fintype I] [Nonempty ι] in
theorem available_of_small (m : H.PosDef) (u : A.PosSemidef) (ht : 0 < t)
    (b : (H⁻¹ * A).trace.re ≤ 1-1/t) : Available deltaForm H A t := by
  obtain ⟨j,l⟩ := exists_nat_gt t
  let k := A.rank+j+1
  have d : A.rank ≤ k+1 := by unfold k; omega
  have g : Step k t := by
    refine ⟨Nat.succ_pos _,ht,l.le.trans ?_⟩
    exact_mod_cast (show j ≤ k+1 by unfold k; omega)
  refine ⟨k,g,u,?_,start_tail m u d⟩
  rw [det_rate m,Fee]
  have a := inv_trace_nonneg m u
  have y := (le_sub_comm.mp (a.trans b))
  have h : 1 ≤ t := (div_le_one ht).mp (by simpa using y)
  refine (mul_le_mul_of_nonneg_left b (mul_nonneg ht.le (sub_nonneg.mpr g.bound))).trans ?_
  rw [show t*((k:ℝ)+1-t)*(1-1/t) = (k+1-t)*(t-1) by field_simp]
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr h)

/-- A positive definite starting matrix and a separate step for each mean. -/
theorem envelope (m : H.PosDef) (e : ∀ i j, (u i j).PosSemidef)
    (ht : ∀ i, 0 < τ i) (b : ∀ i, (H⁻¹ * means p u i).trace.re ≤ 1-1/τ i) :
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ H + ∑ i, τ i • means p u i := by
  exact schedule m e fun i => available_of_small m ((p i).semidefinite (e i)) (ht i) (b i)

theorem resolvent (m : H.PosDef) (e : ∀ i j, (u i j).PosSemidef)
    (b : ∀ i, (H⁻¹ * means p u i).trace.re < 1) :
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ H +
      ∑ i, (1-(H⁻¹ * means p u i).trace.re)⁻¹ • means p u i := by
  apply envelope m e (fun i => inv_pos.mpr (sub_pos.mpr (b i)))
  intro i
  simp

end Deletion

#print axioms Deletion.rank_envelope
#print axioms Deletion.available_of_small
#print axioms Deletion.envelope
#print axioms Deletion.resolvent
