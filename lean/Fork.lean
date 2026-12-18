import Simplex

noncomputable section
open scoped Classical
open Finset
namespace Deletion

variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ}

def stepWeight (D : Type) [Fintype D] (w : Option M) (j : M) :=
  direction w j / Real.sqrt (Fintype.card D)

theorem weight_mass [Nonempty M] (w : D → Option M) [Nonempty D] :
    ∑ i, ∑ j, (stepWeight D (w i) j)^2 = 1 := by
  have k (i : D) : ∑ j, (stepWeight D (w i) j)^2 = 1 / (Fintype.card D:ℝ) := by
    simp only [stepWeight,div_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ Fintype.card D),
      ← Finset.sum_div,mass]
  simp only [k,sum_const,card_univ,nsmul_eq_mul,one_div,mul_inv_cancel₀ (by positivity : (Fintype.card D:ℝ) ≠ 0)]

theorem weight_mul [Nonempty M] (w : D → Option M) [Nonempty D] (a : ℝ) :
    ∑ i, ∑ j, (stepWeight D (w i) j)^2*a = a := by
  simp only [← sum_mul,weight_mass,one_mul]

/-- Incidence data of a tree. The parent of an item has a separate set
of possible children for that item. -/
structure Fork (D M V I : Type) [Fintype D] [Fintype M] [Fintype V] [Fintype I] (L : ℕ) where
  root : V
  parent : I → V
  child : I → M → V
  distinct : ∀ i, Function.Injective (child i)
  apart : ∀ i j, parent i ≠ child i j
  outgoing : ∀ f : V → ℝ, (∀ v, 0 ≤ f v) →
    ∑ i, f (parent i) ≤ Fintype.card D * ∑ v, f v
  incoming : ∀ f : V → ℝ, (∀ v, 0 ≤ f v) →
    f root + ∑ i, ∑ j, f (child i j) ≤ ∑ v, f v
  test : ∀ w : I → Option M, ∃ x : V → ℝ, x root = 1 ∧
    ∑ v, x v ^ 2 = L+1 ∧ ∑ i, x (parent i) ^ 2 = Fintype.card D * (L:ℝ) ∧
    ∀ i j, x (child i j) = stepWeight D (w i) j * x (parent i)

def seed (D M : Type) [Fintype D] [Fintype M] : Fork D M Unit Empty 0 where
  root := ()
  parent := Empty.elim
  child := Empty.elim
  distinct i := i.elim
  apart i := i.elim
  outgoing f hf := by simp; exact mul_nonneg (by positivity) (hf _)
  incoming _ _ := by simp
  test _ := ⟨fun _ => 1,by simp⟩

end Deletion

#print axioms Deletion.weight_mass
#print axioms Deletion.weight_mul
