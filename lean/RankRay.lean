import Tail
import RankStep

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
variable {k : ℕ}

theorem Stage.tail_lift (s : Stage n f) (m : H.IsHermitian) (h : Above f H)
    (a : A.PosSemidef) (b : B.PosSemidef) (r : Tail f H A k) : Tail f (H+B) A k := by
  intro t ht
  rw [add_right_comm]
  have g := a.smul ht.le
  exact (mul_le_mul_of_nonneg_left (s.down (m.add g.isHermitian)
    (s.lift m h g) b a) ht.le).trans (r t ht)

theorem tail_count {l c : Fin (n+1) → ℝ} (s : Stage n f)
    (u : Breakdown (sectionPoly f H A) (sectionPoly (partialAt B f) H A) l c)
    (r : Tail f H A k) : (active l).card ≤ k := by
  apply u.count
  intro t ht
  rw [s.slots.ray_rate]
  exact r t ht

end Deletion

#print axioms Deletion.Stage.tail_lift
#print axioms Deletion.tail_count
