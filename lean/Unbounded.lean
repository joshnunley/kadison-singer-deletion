import Threshold

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Filter Topology
open scoped MatrixOrder ComplexOrder

theorem edge_limit (ε : ℝ) : Tendsto (fun m : ℕ => edge m ε) atTop (𝓝 ((1 + Real.sqrt ε)^2)) := by
  have e : Tendsto (fun m : ℕ => ε/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have k : Tendsto (fun m : ℕ => 1-ε/(m:ℝ)) atTop (𝓝 (1-0:ℝ)) := tendsto_const_nhds.sub e
  simpa only [sub_zero,Real.sqrt_one,edge] using
    (k.sqrt.add (tendsto_const_nhds (x:=Real.sqrt ε))).pow 2

theorem mss_examples {ε h : ℝ} (he : 0 < ε) (e : h < (1+Real.sqrt ε)^2) :
    ∃ m : ℕ, ∃ _ : NeZero m, Hard (Fin m) ε h := by
  obtain ⟨m,u,v⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop ε).and
    ((edge_limit ε).eventually (lt_mem_nhds e))).exists
  have d : 0 < m := by exact_mod_cast he.trans_le u
  let l : NeZero m := ⟨d.ne'⟩
  exact ⟨m,l,edge_lower (Fin m) he (by simpa using u) (by simpa using v)⟩

theorem optimal_all {ε h : ℝ} (he : 0 < ε) :
    (∀ k, Universal k ε h) ↔ (1+Real.sqrt ε)^2 ≤ h := by
  constructor
  · intro z
    by_contra! g
    obtain ⟨m,d,V,I,fv,fi,n,dec,u,x,s,r,t,_,b⟩ := mss_examples he g
    obtain ⟨w,a⟩ := z _ V I (fun _ => Option (Fin m)) (fun _ => uniform _) u
      (fun i j => by obtain ⟨v,l⟩ := x i j; rw [l]; exact outer_pos _) r t s.le
    exact b w a
  intro g _ V I fv d n fi J fj p u e _ t s
  obtain ⟨w,a⟩ := choose_isotropic e he.le t s
  exact ⟨w,a.trans (smul_le_smul_of_nonneg_right g zero_le_one)⟩

end Deletion

#print axioms Deletion.edge_limit
#print axioms Deletion.mss_examples
#print axioms Deletion.optimal_all
