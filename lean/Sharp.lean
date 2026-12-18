import Parameters

noncomputable section
open scoped Classical
open Finset
namespace Deletion

variable {M : Type} [Fintype M] [Nonempty M] {ε h m : ℝ}

/-- m is the rank bound minus one. -/
def edge (m ε : ℝ) := (Real.sqrt (1-ε/m) + Real.sqrt ε)^2

def cutoff (m : ℝ) := m^2/(m+1)

theorem edge_lower (M : Type) [Fintype M] [Nonempty M] (he : 0 < ε)
    (u : ε ≤ Fintype.card M) (e : h < edge (Fintype.card M) ε) :
    Hard M ε h := by
  let m := (Fintype.card M:ℝ)
  let r := 1-ε/m
  have t : 0 < m := by unfold m; positivity
  have f : 0 ≤ r := sub_nonneg.mpr ((div_le_one t).mpr u)
  obtain ⟨b,hb,k⟩ := smaller_amplitude (r:=r) he e
  obtain ⟨d,hd,a,s,q,l⟩ := branching hb f
  obtain ⟨n,hn,c⟩ := padding_count he
  obtain ⟨L,v⟩ := level_count k
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  refine hard_tree (Fin d) M (Fin n) L a b ?_ l ?_ ?_
  · rw [Fintype.card_fin,s]
    exact (add_le_add_right (div_le_div_of_nonneg_right hb.le t.le) r).trans_eq (sub_add_cancel _ _)
  · rwa [Fintype.card_fin]
  rwa [Fintype.card_fin,q]

theorem cutoff_le (t : 0 < m) : cutoff m ≤ m := by
  rw [cutoff,div_le_iff₀ (by positivity)]
  linarith

theorem edge_cutoff (t : 0 < m) : edge m (cutoff m) = m+1 := by
  have h : 1-cutoff m / m = 1/(m+1) := by unfold cutoff; field_simp; ring
  rw [edge,h,cutoff,Real.sqrt_div (by norm_num),Real.sqrt_div (by positivity),
    Real.sqrt_one,Real.sqrt_sq t.le,← add_div,div_pow,Real.sq_sqrt (by positivity),add_comm 1]
  field_simp

theorem Hard.weaken {η : ℝ} (d : Hard M ε h) (l : ε ≤ η) : Hard M η h := by
  obtain ⟨V,I,fv,fi,n,g,u,p,s,k,r,x,b⟩ := d
  exact ⟨V,I,fv,fi,n,g,u,p,s,k,fun i => (r i).trans l,x,b⟩

/-- Every smaller threshold fails, throughout the Xu–Xu–Zhu range and
also on the plateau beyond it. -/
theorem sharp_examples (M : Type) [Fintype M] [Nonempty M] (he : 0 < ε)
    (e : h < edge (Fintype.card M) (min ε (cutoff (Fintype.card M)))) :
    Hard M ε h := by
  have t : 0 < (Fintype.card M : ℝ) := by positivity
  exact (edge_lower M (lt_min he (by unfold cutoff; positivity))
    ((min_le_right _ _).trans (cutoff_le t)) e).weaken (min_le_left _ _)

end Deletion

#print axioms Deletion.edge_lower
#print axioms Deletion.cutoff_le
#print axioms Deletion.edge_cutoff
#print axioms Deletion.Hard.weaken
#print axioms Deletion.sharp_examples
