import Hard

noncomputable section
open scoped Classical
open Finset
namespace Deletion


theorem smaller_amplitude {ε r h : ℝ} (he : 0 < ε)
    (e : h < (Real.sqrt r + Real.sqrt ε)^2) :
    ∃ b : ℝ, b^2 < ε ∧ h < (Real.sqrt r + b)^2 := by
  have l : Real.sqrt h < Real.sqrt r + Real.sqrt ε :=
    (Real.sqrt_lt' (by positivity)).mpr e
  have v : max 0 (Real.sqrt h - Real.sqrt r) < Real.sqrt ε :=
    max_lt (by positivity) (by linarith)
  obtain ⟨b,t,f⟩ := exists_between v
  obtain ⟨g,d⟩ := max_lt_iff.mp t
  exact ⟨b,by nlinarith [Real.sq_sqrt he.le],(Real.sqrt_lt' (by positivity)).mp (by linarith)⟩

theorem branching {ε b r : ℝ} (hb : b^2 < ε) (hr : 0 ≤ r) :
    ∃ d : ℕ, 0 < d ∧ ∃ a : ℝ, d*a^2 = r ∧ Real.sqrt d * a = Real.sqrt r ∧ a^2+b^2 ≤ ε := by
  obtain ⟨d,t⟩ := exists_nat_gt (r/(ε-b^2))
  have u : (0:ℝ) < d := lt_of_le_of_lt (div_nonneg hr (sub_nonneg.mpr hb.le)) t
  have k := (div_lt_iff₀ (sub_pos.mpr hb)).mp t
  have m : 0 < Real.sqrt d := by positivity
  refine ⟨d,by exact_mod_cast u,Real.sqrt r/Real.sqrt d,?_,?_,?_⟩
  · rw [div_pow,Real.sq_sqrt hr,Real.sq_sqrt u.le,← mul_div_assoc,mul_div_cancel_left₀ _ u.ne']
  · rw [← mul_div_assoc,mul_div_cancel_left₀ _ m.ne']
  rw [div_pow,Real.sq_sqrt hr,Real.sq_sqrt u.le,← le_sub_iff_add_le,div_le_iff₀ u]
  linarith

theorem padding_count {ε : ℝ} (h : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ 1/(n:ℝ) ≤ ε := by
  obtain ⟨n,t⟩ := exists_nat_gt (1/ε)
  have u : (0:ℝ) < n := (one_div_pos.mpr h).trans t
  exact ⟨n,by exact_mod_cast u,(div_le_iff₀ u).mpr (by linarith [(div_lt_iff₀ h).mp t])⟩

theorem level_count {h x : ℝ} (e : h < x) : ∃ L : ℕ, h*(L+1) < x*L := by
  obtain ⟨L,t⟩ := exists_nat_gt (h/(x-h))
  exact ⟨L,by linarith [(div_lt_iff₀ (sub_pos.mpr e)).mp t]⟩

end Deletion

#print axioms Deletion.smaller_amplitude
#print axioms Deletion.branching
#print axioms Deletion.padding_count
#print axioms Deletion.level_count
