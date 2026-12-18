import DetTensor

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}

def Mirrors (f : Mat ι × ℂ → ℂ) := ∀ H : Mat ι, read f Hᴴ = conj (read f H)

theorem mirror_det : Mirrors (deltaForm (ι:=ι)) := by
  intro H
  exact det_conjTranspose H

omit [Fintype ι] [DecidableEq ι] in
theorem Mirrors.real (h : Mirrors f) (m : H.IsHermitian) : ((read f H).re : ℂ) = read f H := by
  rw [← Complex.conj_eq_iff_re,← h H,m.eq]

omit [Fintype ι] [DecidableEq ι] in
theorem Mirrors.line (h : Mirrors f) (s : Slots n f) (m : A.IsHermitian) (H : Mat ι) :
    Polynomial.map (starRingEnd ℂ) (sectionPoly f H A) = sectionPoly f Hᴴ A := by
  apply Polynomial.funext
  intro z
  obtain ⟨t,rfl⟩ := (starRingEnd ℂ).surjective z
  rw [eval_map_apply,s.section_eval,s.section_eval,← h,conjTranspose_add,conjTranspose_smul,m.eq]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem Mirrors.insert (h : Mirrors f) (s : Slots n f) (m : A.IsHermitian) :
    Mirrors (partialAt A f) := by
  intro H
  change (sectionPoly f Hᴴ A).coeff 1 = conj ((sectionPoly f H A).coeff 1)
  rw [← h.line s m,coeff_map]

omit [Fintype ι] [DecidableEq ι] in
theorem Mirrors.step (h : Mirrors f) (s : Slots n f) (m : A.IsHermitian) :
    Mirrors (advance A f) := by
  intro H
  rw [read_step,read_step,h,(h.insert s m),map_sub]

omit [DecidableEq ι] in
theorem real_root (h : Mirrors f) (s : Slots n f) (u : Stable f)
    (m : H.IsHermitian) (a : A.PosDef) (e : (sectionPoly f H A).eval z = 0) :
    (z.re:ℂ) = z := by
  have b (w : ℂ) (r : (sectionPoly f H A).eval w = 0) : w.im ≤ 0 := by
    rw [s.section_eval] at r
    exact le_of_not_gt fun t => u _ (enter m a t) r
  have p := b z e
  have c := h.line s a.isHermitian H
  rw [m.eq] at c
  have d : (sectionPoly f H A).eval (conj z) = 0 := by
    simpa only [c,e,map_zero] using (eval_map_apply (p:=sectionPoly f H A) (starRingEnd ℂ) z)
  have q := b _ d
  rw [Complex.conj_im] at q
  rw [← Complex.conj_eq_iff_re,Complex.conj_eq_iff_im]
  linarith

def Above (f : Mat ι × ℂ → ℂ) (H : Mat ι) :=
  0 < (read f H).re ∧ ∀ K : Mat ι, K.PosDef → 0 < (read f (H+K)).re

omit [Fintype ι] [DecidableEq ι] in
theorem Above.raise (b : Above f H) (k : K.PosDef) : Above f (H+K) := by
  refine ⟨b.2 K k,fun M u => ?_⟩
  rw [add_assoc]
  exact b.2 _ (k.add u)

omit [Fintype ι] [DecidableEq ι] in
theorem Above.line (b : Above f H) (a : A.PosDef) (ht : 0 ≤ t) :
    0 < (read f (H+(t:ℂ) • A)).re := by
  rw [Complex.coe_smul]
  rcases ht.eq_or_lt with e|e
  · subst t; simpa using b.1
  exact b.2 _ (a.smul e)

omit [DecidableEq ι] in
theorem Above.negative (b : Above f H) (h : Mirrors f) (s : Slots n f) (u : Stable f)
    (m : H.IsHermitian) (a : A.PosDef) : Negative (sectionPoly f H A) := by
  intro z e
  have r := real_root h s u m a e
  refine ⟨z.re,lt_of_not_ge (fun t => ?_),r.symm⟩
  have v := b.line a t
  rw [← s.section_eval,r,e,Complex.zero_re] at v
  exact lt_irrefl _ v

end Deletion

#print axioms Deletion.mirror_det
#print axioms Deletion.Mirrors.real
#print axioms Deletion.Mirrors.line
#print axioms Deletion.Mirrors.insert
#print axioms Deletion.Mirrors.step
#print axioms Deletion.real_root
#print axioms Deletion.Above.raise
#print axioms Deletion.Above.line
#print axioms Deletion.Above.negative
