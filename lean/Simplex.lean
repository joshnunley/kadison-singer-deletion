import Allocate

noncomputable section
open scoped Classical
open Finset
namespace Deletion

variable {M : Type} [Fintype M] [Nonempty M]

def unitEntry (i j : M) : ℝ := if i = j then 1 else 0

def gap (M : Type) [Fintype M] :=
  (Real.sqrt ((Fintype.card M:ℝ)+1)-1)/(Fintype.card M:ℝ)

def raw (w : Option M) (j : M) : ℝ := w.elim (-1)
  (fun i => Real.sqrt ((Fintype.card M:ℝ)+1) * unitEntry i j - gap M)

def direction (w : Option M) (j : M) :=
  raw w j / Real.sqrt (Fintype.card M)

theorem gap_eq (M : Type) [Fintype M] [Nonempty M] :
    (Fintype.card M:ℝ)*gap M = Real.sqrt ((Fintype.card M:ℝ)+1)-1 :=
  mul_div_cancel₀ _ (by positivity)

theorem gap_cross (M : Type) [Fintype M] [Nonempty M] :
    1-2*Real.sqrt ((Fintype.card M:ℝ)+1)*gap M + Fintype.card M*gap M^2 = 0 := by
  generalize h : Real.sqrt ((Fintype.card M:ℝ)+1) = r
  have a := gap_eq M
  rw [h] at a
  have b := Real.sq_sqrt (by positivity : (0:ℝ) ≤ Fintype.card M+1)
  rw [h] at b
  apply mul_left_cancel₀ (by positivity : (Fintype.card M:ℝ) ≠ 0)
  linear_combination ((Fintype.card M:ℝ)*gap M-r-1)*a - b

theorem centered (j : M) : ∑ w, direction w j = 0 := by
  rw [show (∑ w, direction w j) = (∑ w, raw w j) / Real.sqrt (Fintype.card M)
      from (Finset.sum_div ..).symm]
  simp [Fintype.sum_option,raw,unitEntry,sum_sub_distrib,gap_eq]

theorem raw_mass (w : Option M) : ∑ j, raw w j ^ 2 = (Fintype.card M : ℝ) := by
  cases w with
  | none => simp [raw]
  | some i =>
    simp only [raw,Option.elim_some,sub_sq,mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ Fintype.card M+1),
      sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum,← sum_mul]
    simp [unitEntry]
    linarith [gap_cross M]

theorem mass (w : Option M) : ∑ j, direction w j ^ 2 = 1 := by
  simp only [direction,div_pow,← Finset.sum_div,raw_mass,Real.sq_sqrt (by positivity : (0:ℝ) ≤ Fintype.card M)]
  exact div_self (by positivity)

theorem raw_cross (i j : M) :
    ∑ w, raw w i * raw w j = (Fintype.card M+1:ℝ) * unitEntry i j := by
  rw [Fintype.sum_option]
  let r := Real.sqrt ((Fintype.card M:ℝ)+1)
  have f (l : M) : raw (some l) i * raw (some l) j =
      r^2 * (unitEntry l i * unitEntry l j) - r*gap M * (unitEntry l i + unitEntry l j)
      + gap M^2 := by simp only [raw,r,Option.elim_some]; ring
  simp only [f,sum_add_distrib,sum_sub_distrib,← mul_sum]
  simp [raw,unitEntry,r]
  rw [eq_comm (a:=j) (b:=i),Real.sq_sqrt (by positivity)]
  split <;> linarith [gap_cross M]

theorem covariance (i j : M) :
    ∑ w, direction w i * direction w j =
      (Fintype.card (Option M):ℝ) * (unitEntry i j / Fintype.card M) := by
  simp only [direction,div_mul_div_comm,← Finset.sum_div,raw_cross,
    Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ Fintype.card M),Fintype.card_option,
    Nat.cast_add,Nat.cast_one]
  rw [mul_div_assoc]

end Deletion

#print axioms Deletion.gap_eq
#print axioms Deletion.gap_cross
#print axioms Deletion.centered
#print axioms Deletion.raw_mass
#print axioms Deletion.mass
#print axioms Deletion.raw_cross
#print axioms Deletion.covariance
