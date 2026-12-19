import Schedule

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Mat ι}
    {f : Mat ι × ℂ → ℂ} {n : ℕ} {t : ℝ}
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {p : ∀ i, Law (J i)} {u : ∀ i, J i → Mat ι}

/-- The factorization holds on the negative half-axis as well. -/
theorem Stage.retreat_at (s : Stage n f) (m : H.IsHermitian) (h : Above f H)
    (a : A.PosSemidef) (ht : 0 ≤ t) (b : t * barrier f H A < 1) :
    0 < (read f (H - t • A)).re := by
  obtain ⟨l,c,d⟩ := s.breakdown m h a a
  rw [← s.rate, d.totals.1] at b
  have v (i) : 0 < 1 - t*l i :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left
      (single_le_sum (f:=l) (fun j _ => d.pos j) (mem_univ i)) ht).trans_lt b)
  have e := d.shape (↑(-t) : ℂ)
  rw [s.slots.section_eval,Complex.coe_smul,neg_smul,← sub_eq_add_neg,s.slots.constant] at e
  have q : (∏ i, (1 + (↑(-t):ℂ) * (l i:ℂ))) = ↑(∏ i, (1 - t*l i)) := by
    simp [sub_eq_add_neg]
  rw [e,q,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re]
  exact mul_pos h.1 (prod_pos fun i _ => v i)

theorem Stage.retreat (s : Stage n f) (m : H.IsHermitian) (h : Above f H)
    (a : A.PosSemidef) (ht : 0 ≤ t) (b : t * barrier f H A < 1) :
    Above f (H - t • A) := by
  refine ⟨s.retreat_at m h a ht b,fun K k => ?_⟩
  rw [sub_add_eq_add_sub]
  exact s.retreat_at (m.add k.isHermitian) (h.raise k) a ht
    ((mul_le_mul_of_nonneg_left (s.down m h k.posSemidef a) ht).trans_lt b)

/-- A passive PSD direction can be tracked through an arbitrary schedule. -/
theorem Stage.passive {A : I → Mat ι} {τ : I → ℝ}
    (s : Stage n f) (m : H.IsHermitian) (h : Above f H) (b : B.PosSemidef)
    (e : ∀ i, Available f H (A i) (τ i)) (l : List I) :
    barrier (addList (l.map A) f) (H+(l.map fun i => τ i • A i).sum) B ≤
      barrier f H B := by
  have d (i) := (e i).choose_spec.2.psd
  have ht (i) := (e i).choose_spec.1.pos
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨p,r⟩ := s.propagate m h e l
    have y := s.run (psd_map d l)
    have j := m.add (psd_map (A:=fun i => τ i • A i)
      (fun i => (d i).smul (ht i).le) l).sum.isHermitian
    obtain ⟨k,g,u⟩ := r i
    rw [List.map_cons,List.map_cons,List.sum_cons,add_comm (τ i • A i),← add_assoc,add_cons]
    exact (u.control g y j p b).trans ih

end Deletion

#print axioms Deletion.Stage.retreat_at
#print axioms Deletion.Stage.retreat
#print axioms Deletion.Stage.passive
