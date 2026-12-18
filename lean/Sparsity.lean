import Load

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ}
variable [DecidableEq V] {p c : V} {T : Fork D M V I L}

theorem load_rank (p : V) (c : M → V) (a b : ℝ) :
    (Matrix.diagonal (asComplex (loadAt p c a b))).rank ≤ Fintype.card M + 1 := by
  rw [rank_diagonal]
  let g : Option M → V := fun i => i.elim p c
  have r : {v | asComplex (loadAt p c a b) v ≠ 0} ⊆ Set.range g := by
    intro v h
    by_contra u
    have z : v ≠ p := fun e => u ⟨none,e.symm⟩
    have d (i : M) : v ≠ c i := fun e => u ⟨some i,e.symm⟩
    exact h (by simp [asComplex,loadAt,hit,z,d])
  exact (Fintype.card_le_of_injective _ (Set.inclusion_injective r)).trans
    ((Fintype.card_range_le g).trans_eq Fintype.card_option)

theorem play_rank [Nonempty M] (p : V) (c : M → V) (a b : ℝ) :
    ((uniform (Option M)).mean (play p c a b)).rank ≤ Fintype.card M + 1 := by
  rw [play_mean]
  exact load_rank p c a b

theorem play_trace [Nonempty M] (p : V) (c : M → V) (a b : ℝ) :
    ((uniform (Option M)).mean (play p c a b)).trace.re = a^2+b^2 := by
  rw [play_mean,trace_diagonal,Complex.re_sum]
  exact load_sum p c a b

def totalLoad (T : Fork D M V I L) (a b : ℝ) (v : V) :=
  ∑ i, loadAt (T.parent i) (T.child i) a b v

theorem total_nonneg (T : Fork D M V I L) (a b : ℝ) (v : V) : 0 ≤ totalLoad T a b v :=
  sum_nonneg fun _ _ => load_nonneg _ _ _ _ _

theorem total_bound (T : Fork D M V I L) (a b : ℝ) (v : V) :
    totalLoad T a b v ≤ Fintype.card D*a^2 + b^2/(Fintype.card M : ℝ) := by
  let f (u : V) := hit u v
  have h (u : V) : 0 ≤ f u := by unfold f hit; split <;> simp
  have e : ∑ u, f u = 1 := by simp [f,hit]
  have k := T.outgoing f h
  have l := (le_add_of_nonneg_left (h _)).trans (T.incoming f h)
  rw [e,mul_one] at k
  rw [e] at l
  simp only [totalLoad,loadAt,sum_add_distrib,← mul_sum]
  rw [mul_comm (Fintype.card D:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left k (sq_nonneg a))
    (mul_le_of_le_one_right (by positivity) l)

end Deletion

#print axioms Deletion.load_rank
#print axioms Deletion.play_rank
#print axioms Deletion.play_trace
#print axioms Deletion.total_nonneg
#print axioms Deletion.total_bound
