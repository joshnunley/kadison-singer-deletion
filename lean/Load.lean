import Atom

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ}
variable [DecidableEq V] {p c : V} {T : Fork D M V I L}

def loadAt (p : V) (c : M → V) (a b : ℝ) (u : V) :=
  a^2 * hit p u + b^2/(Fintype.card M : ℝ) * ∑ j, hit (c j) u

omit [Fintype V] in
theorem load_nonneg (p : V) (c : M → V) (a b : ℝ) (u : V) :
    0 ≤ loadAt p c a b u := by
  unfold loadAt hit
  positivity

theorem load_sum [Nonempty M] (p : V) (c : M → V) (a b : ℝ) :
    ∑ u, loadAt p c a b u = a^2 + b^2 := by
  simp only [loadAt,sum_add_distrib,← mul_sum]
  rw [sum_comm (f:=fun i j => hit (c j) i)]
  have q (v : V) : ∑ u, hit v u = 1 := by simp [hit]
  simp only [q,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [div_mul_cancel₀ _ (by positivity)]

omit [Fintype V] in
theorem pair_hit (p u v : V) : hit p u * hit p v = if u = v then hit p u else 0 := by
  unfold hit
  split_ifs <;> first | (subst_vars; contradiction) | norm_num

omit [Fintype V] in
theorem play_mean [Nonempty M] (p : V) (c : M → V) (a b : ℝ) :
    (uniform (Option M)).mean (play p c a b) = Matrix.diagonal (asComplex (loadAt p c a b)) := by
  ext u v
  simp only [Law.mean,uniform,play,Matrix.sum_apply,Matrix.smul_apply,
    real_entry,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_sum,
    ← mul_sum,atom,affine_cov,Matrix.diagonal_apply,asComplex,loadAt]
  rw [mul_mul_mul_comm a _ a _]
  simp only [pair_hit]
  by_cases e : u = v
  · simp [e,sq]
  simp [e]

end Deletion

#print axioms Deletion.load_nonneg
#print axioms Deletion.load_sum
#print axioms Deletion.pair_hit
#print axioms Deletion.play_mean
