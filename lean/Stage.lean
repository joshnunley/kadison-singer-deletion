import RealForm
import Undo

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}

/-- The determinant tensor after an arbitrary number of insertions. -/
structure Stage (n : ℕ) (f : Mat ι × ℂ → ℂ) : Prop where
  slots : Slots (n+1) f
  head : ∀ A : Mat ι, f (vec A) = A.det
  mirrors : Mirrors f
  stable : Stable f

theorem start (d : Fintype.card ι = n+1) : Stage n (deltaForm (ι:=ι)) where
  slots := d ▸ delta_slots ι
  head := fun _ => rfl
  mirrors := mirror_det
  stable := stable_det

theorem Stage.next (s : Stage n f) (a : A.PosSemidef) : Stage n (advance A f) where
  slots := s.slots.advance _
  head := fun B => (top_step _ _ _).trans (s.head B)
  mirrors := s.mirrors.step s.slots a.isHermitian
  stable := s.stable.step s.slots a


theorem Stage.degree (s : Stage n f) (H : Mat ι) (a : A.PosDef) :
    (sectionPoly f H A).degree = ↑(n+1 : ℕ) := by
  refine degree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_degree_le.mp
    (s.slots.size (base H) (vec A))) ?_
  rw [sectionPoly,s.slots.top,s.head]
  exact a.det_pos.ne'

theorem Stage.smaller (s : Stage n f) (H B : Mat ι) (a : A.PosDef) :
    (sectionPoly (partialAt B f) H A).degree < (sectionPoly f H A).degree := by
  rw [s.degree H a]
  exact (natDegree_le_iff_degree_le.mp ((s.slots.partial B).size _ _)).trans_lt
    (by exact_mod_cast Nat.lt_succ_self n)

theorem Stage.negative (s : Stage n f) (m : H.IsHermitian) (h : Above f H) (a : A.PosDef) :
    Negative (sectionPoly f H A) :=
  h.negative s.mirrors s.slots s.stable m a

def barrier (f : Mat ι × ℂ → ℂ) (H A : Mat ι) := (read (partialAt A f) H / read f H).re

theorem Stage.rate (s : Stage n f) (H A : Mat ι) :
    Deletion.rate (sectionPoly f H A) 0 = barrier f H A := by
  rw [Deletion.rate,Complex.ofReal_zero,slope,s.slots.constant,s.slots.first,barrier]

end Deletion

#print axioms Deletion.start
#print axioms Deletion.Stage.next
#print axioms Deletion.Stage.degree
#print axioms Deletion.Stage.smaller
#print axioms Deletion.Stage.negative
#print axioms Deletion.Stage.rate
