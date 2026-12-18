import ContinuousSlots

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}
open Filter Topology

/-- When some directions are singular, take a limit of the factor lists,
allowing zero entries. No rank bound is imposed on the approximations. -/
theorem Stage.breakdown (s : Stage n f) (m : H.IsHermitian) (h : Above f H)
    (a : A.PosSemidef) (b : B.PosSemidef) :
    ∃ l c : Fin (n+1) → ℝ, Breakdown (sectionPoly f H A)
      (sectionPoly (partialAt B f) H A) l c := by
  let U (i : ℕ) := (1/(i+1:ℝ)) • (1 : Mat ι) + A
  have r (i : ℕ) : (U i).PosDef :=
    (PosDef.one.smul (by positivity)).add_posSemidef a
  have e : Tendsto U atTop (𝓝 A) := by
    have k : Tendsto (fun i : ℕ => 1/(i+1:ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [U] using (k.smul (tendsto_const_nhds (x:=(1:Mat ι)))).add (tendsto_const_nhds (x:=A))
  refine compact_factors (s.slots.transition H e) ((s.slots.partial B).transition H e)
    (by rw [s.slots.constant]; exact fun x => h.1.ne' (congrArg Complex.re x)) (fun i => ?_)
  exact (s.stable.vertical_psd s.slots m (r i) b).ordinary.breakdown
    (s.negative m h (r i)) (s.smaller H B (r i)) (s.degree H (r i))

theorem Stage.negative_psd (s : Stage n f) (m : H.IsHermitian) (h : Above f H)
    (a : A.PosSemidef) : Negative (sectionPoly f H A) := by
  obtain ⟨_,_,k⟩ := s.breakdown m h a a
  exact factored_negative (by rw [s.slots.constant]; exact fun x => h.1.ne' (congrArg Complex.re x))
    k.pos k.shape

theorem Stage.lift (s : Stage n f) (m : H.IsHermitian) (h : Above f H)
    (a : A.PosSemidef) : Above f (H+A) := by
  refine ⟨?_,fun K k => ?_⟩
  · obtain ⟨l,c,d⟩ := s.breakdown m h a a
    have u := d.shape 1
    simp only [s.slots.section_eval,zero_smul,one_smul,add_zero,one_mul] at u
    have v : 0 < ∏ i, (1+l i) := prod_pos (fun i _ =>
      add_pos_of_pos_of_nonneg zero_lt_one (d.pos i))
    rw [u,show (∏ i, (1+(l i:ℂ))) = ((∏ i, (1+l i):ℝ):ℂ) by push_cast; rfl,
      Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]
    exact mul_pos h.1 v
  rw [add_assoc,add_comm A K]
  exact h.2 _ (k.add_posSemidef a)

end Deletion

#print axioms Deletion.Stage.breakdown
#print axioms Deletion.Stage.negative_psd
#print axioms Deletion.Stage.lift
