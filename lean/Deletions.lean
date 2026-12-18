import CancelRoot

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}

/-- All roots are real and strictly negative. This excludes the zero polynomial. -/
def Negative (p : ℂ[X]) :=
  ∀ z : ℂ, p.eval z = 0 → ∃ r : ℝ, r < 0 ∧ z = r

theorem Negative.away (h : Negative p) (ht : 0 ≤ t) : p.eval (t:ℂ) ≠ 0 := by
  intro e
  obtain ⟨r,f,w⟩ := h _ e
  exact (ht.trans_lt (show t < 0 from (Complex.ofReal_injective w).trans_lt f)).false

theorem Negative.ne (h : Negative p) : p ≠ 0 := by
  intro a
  exact h.away (le_refl 0) (by simp [a])

theorem Negative.drop (h : Negative (q*p)) : Negative p :=
  fun z e => h z (by rw [eval_mul,e,mul_zero])

theorem Negative.split (h : Negative p) (k : p.degree ≠ 0) :
    ∃ (r : ℝ) (u : ℂ[X]), r < 0 ∧ p = (X-C (r:ℂ))*u ∧ Negative u := by
  obtain ⟨z,e⟩ := (IsAlgClosed.splits p).exists_eval_eq_zero k
  obtain ⟨r,b,rfl⟩ := h z e
  obtain ⟨u,a⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr e)
  rw [a] at h
  exact ⟨r,u,b,a,h.drop⟩

end Deletion

#print axioms Deletion.Negative.away
#print axioms Deletion.Negative.ne
#print axioms Deletion.Negative.drop
#print axioms Deletion.Negative.split
