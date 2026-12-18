import HalfPlane

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}

def Stable (f : Mat ι × ℂ → ℂ) := ∀ H, Upper H → read f H ≠ 0

omit [DecidableEq ι] in
theorem Upper.move (m : Upper H) (a : A.PosSemidef) (h : 0 ≤ z.im) : Upper (H+z • A) := by
  intro x u
  rw [form_im a.isHermitian]
  exact add_pos_of_pos_of_nonneg (m x u) (mul_nonneg h (a.re_dotProduct_nonneg x))

omit [DecidableEq ι] in
theorem enter (m : H.IsHermitian) (a : A.PosDef) (h : 0 < z.im) : Upper (H+z • A) := by
  intro x u
  rw [form_im a.isHermitian,form_real m,zero_add]
  exact mul_pos h (form_pos a u)

omit [DecidableEq ι] in
theorem Stable.lower (h : Stable f) (s : Slots n f) (m : Upper H) (a : A.PosSemidef) :
    slope (sectionPoly f H A) 0 = 0 ∨ (slope (sectionPoly f H A) 0).im < 0 := by
  apply slope_lower
  intro z z₀
  rw [s.section_eval]
  exact h _ (m.move a z₀)

omit [DecidableEq ι] in
theorem Stable.step (h : Stable f) (s : Slots n f) (a : A.PosSemidef) : Stable (advance A f) := by
  intro H m
  rw [read_step]
  intro e
  have t : slope (sectionPoly f H A) 0 = 1 := by
    rw [slope,s.first,s.constant,← sub_eq_zero.mp e,div_self (h _ m)]
  have l := h.lower s m a
  simp [t] at l

theorem Stable.vertical_psd (h : Stable f) (s : Slots (n+1) f) (m : H.IsHermitian)
    (a : A.PosDef) (b : B.PosSemidef) :
    Vertical (sectionPoly f H A) (sectionPoly (partialAt B f) H A) := by
  have e (z : ℂ) : (sectionPoly (partialAt B f) H A).eval z /
      (sectionPoly f H A).eval z = slope (sectionPoly f (H+z • A) B) 0 := by
    rw [(s.partial B).section_eval,s.section_eval,slope,s.first,s.constant]
  constructor
  · intro z hz
    rw [s.section_eval]
    exact h _ (enter m a hz)
  · intro z hz
    rw [e]
    rcases h.lower s (enter m a hz) b with d|d
    · rw [d]; simp
    exact d.le
  obtain ⟨c,cp,g⟩ := uniform_ratio a (PosDef.one.add_posSemidef b)
  refine ⟨(n+1:ℕ)/c,?_⟩
  intro z hz
  rw [e,le_div_iff₀ cp,mul_comm _ c,← mul_assoc]
  have u (w : ℂ) (hw : -w.im < c*z.im) :
      (sectionPoly f (H+z • A) B).eval w ≠ 0 := by
    rw [s.section_eval]
    apply h
    intro x hx
    rw [form_im b.isHermitian,form_im a.isHermitian,form_real m,zero_add]
    have v : 0 ≤ (form B x).re := b.re_dotProduct_nonneg x
    have k := mul_le_mul_of_nonneg_right hw.le v
    have d : c*(form B x).re < (form A x).re := by
      apply lt_of_lt_of_le _ (g x hx)
      apply mul_lt_mul_of_pos_left _ cp
      have r : 0 < (form 1 x).re := form_pos PosDef.one hx
      rw [show form (1+B) x = form 1 x + form B x by simp only [form,add_mulVec,dotProduct_add],
        Complex.add_re]
      exact lt_add_of_pos_left _ r
    nlinarith [mul_lt_mul_of_pos_left d hz]
  exact (slope_bound (mul_pos cp hz) u).trans
    (Nat.cast_le.mpr (s.size (base _) (vec _)))

theorem Stable.vertical (h : Stable f) (s : Slots (n+1) f) (m : H.IsHermitian)
    (a : A.PosDef) (b : B.PosDef) :
    Vertical (sectionPoly f H A) (sectionPoly (partialAt B f) H A) :=
  h.vertical_psd s m a b.posSemidef

end Deletion

#print axioms Deletion.Upper.move
#print axioms Deletion.enter
#print axioms Deletion.Stable.lower
#print axioms Deletion.Stable.step
#print axioms Deletion.Stable.vertical_psd
#print axioms Deletion.Stable.vertical
