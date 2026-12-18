import RankRay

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

structure Step (k : ℕ) (t : ℝ) : Prop where
  index : 0 < k
  pos : 0 < t
  bound : t ≤ k+1

structure Ready (f : Mat ι × ℂ → ℂ) (H A : Mat ι) (k : ℕ) (t : ℝ) : Prop where
  psd : A.PosSemidef
  fee : Fee k t (barrier f H A)
  tail : Tail f H A (k+1)

theorem Ready.raise (u : Ready f H A k t) (g : Step k t)
    (s : Stage n f) (m : H.IsHermitian) (h : Above f H) (b : B.PosSemidef) :
    Ready f (H+B) A k t :=
  ⟨u.psd,u.fee.down g.pos g.bound (s.down m h b u.psd),s.tail_lift m h u.psd b u.tail⟩

theorem Ready.move (u : Ready f H A k t) (g : Step k t) (s : Stage n f)
    (m : H.IsHermitian) (h : Above f H) :
    Above (advance A f) (H+t • A) := by
  obtain ⟨l,c,d⟩ := s.breakdown m h u.psd u.psd
  have e := u.fee
  rw [← s.rate] at e
  have r := d.safe_rank g.index g.pos g.bound e (tail_count s d u.tail)
  rw [s.slots.ray_rate] at r
  have v := u.psd.smul g.pos.le
  exact s.retain (m.add v.isHermitian) (s.lift m h v) u.psd (sub_pos.mp r)

theorem Ready.control (u : Ready f H A k t) (g : Step k t) (s : Stage n f)
    (m : H.IsHermitian) (h : Above f H) (b : B.PosSemidef) :
    barrier (advance A f) (H+t • A) B ≤ barrier f H B := by
  obtain ⟨l,c,d⟩ := s.breakdown m h u.psd b
  have e := u.fee
  rw [← s.rate] at e
  have v := d.control_rank (s.negative_psd m h u.psd) g.index g.pos g.bound e
    (tail_count s d u.tail)
  rw [s.slots.ray_score,zero_smul,add_zero] at v
  rw [barrier,s.slots.deriv_step,← Complex.coe_smul t A,
    (s.slots.partial B).read_step_at,s.slots.read_step_at]
  exact v

/-- The same inequality at each translated point carries the rank
information to the next determinant tensor. -/
theorem Ready.pass {l : ℕ} {r : ℝ} (u : Ready f H A k t) (v : Ready f H B l r)
    (g : Step k t) (d : Step l r) (s : Stage n f) (m : H.IsHermitian) (h : Above f H) :
    Ready (advance A f) (H+t • A) B l r := by
  refine ⟨v.psd,v.fee.down d.pos d.bound (u.control g s m h v.psd),?_⟩
  intro x hx
  have b := v.psd.smul hx.le
  have z := (u.raise g s m h b).control g s (m.add b.isHermitian) (s.lift m h b) v.psd
  rw [add_right_comm]
  exact (mul_le_mul_of_nonneg_left z hx.le).trans (v.tail x hx)

end Deletion

#print axioms Deletion.Ready.raise
#print axioms Deletion.Ready.move
#print axioms Deletion.Ready.control
#print axioms Deletion.Ready.pass
