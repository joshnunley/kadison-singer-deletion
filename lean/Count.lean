import Paving

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {R : Type} [DecidableEq R] {w : ι → R} {j : R} {ε : ℝ}

def stages (ε : ℝ) : ℕ := ⌈12/ε^2⌉₊
abbrev Colors (ε : ℝ) := Fin (stages ε) × Fin (stages ε)

theorem stages_pos (h : 0 < ε) : 0 < stages ε :=
  Nat.ceil_pos.mpr (by positivity)

theorem colors_ne (h : 0 < ε) : Nonempty (Colors ε) :=
  ⟨⟨0,stages_pos h⟩,⟨0,stages_pos h⟩⟩

theorem color_count (h : 0 < ε) (s : ε ≤ 1) :
    (Fintype.card (Colors ε) : ℝ) ≤ 169/ε^4 := by
  have d := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 12/ε^2)
  have r : (stages ε : ℝ) ≤ 13/ε^2 := by
    refine d.le.trans ?_
    field_simp
    nlinarith
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact (mul_self_le_mul_self (by positivity) r).trans_eq (by ring)

theorem finite_paving [Nonempty ι] (h : 0 < ε) (s : ε ≤ 1)
    (l : -1 ≤ A) (r : A ≤ 1) (z : ∀ i, A i i = 0) :
    ∃ w : ι → Colors ε, ∀ j x, OnBlock w j x →
      |(form A x).re| ≤ ε * (form 1 x).re := by
  have v := stages_pos h
  let : NeZero (stages ε) := ⟨v.ne'⟩
  obtain ⟨w,p⟩ := both_sides (Fin (stages ε)) l r z
  have b : 2*quota (Fin (stages ε)) (1/2)-1 ≤ ε := by
    rw [quota,Fintype.card_fin]
    apply paving_arith (by positivity) h s
    rw [inv_le_comm₀ (by positivity) (by positivity),inv_div]
    exact Nat.le_ceil _
  refine ⟨w,fun j x e => (p j x e).trans (mul_le_mul_of_nonneg_right b ?_)⟩
  exact (Complex.nonneg_iff.mp (PosSemidef.one.dotProduct_mulVec_nonneg x)).1

end Deletion

#print axioms Deletion.stages_pos
#print axioms Deletion.colors_ne
#print axioms Deletion.color_count
#print axioms Deletion.finite_paving
