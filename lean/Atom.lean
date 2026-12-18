import Moments
import Levels
import Partition

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ}
variable [DecidableEq V] {p c : V} {T : Fork D M V I L}

def asComplex (x : V → ℝ) : V → ℂ := fun v => x v

omit [Fintype V] [DecidableEq V] in
theorem real_entry (x : V → ℝ) (u v : V) :
    outer (asComplex x) u v = (x u:ℂ) * (x v:ℂ) := by
  simp [outer,asComplex,vecMulVec]

omit [DecidableEq V] in
theorem real_eval (x y : V → ℝ) :
    (form (outer (asComplex x)) (asComplex y)).re = (x ⬝ᵥ y)^2 := by
  have e : star (asComplex x) ⬝ᵥ asComplex y = (↑(x ⬝ᵥ y):ℂ) := by
    simp [asComplex,dotProduct]
  have k : star (asComplex y) ⬝ᵥ asComplex x = (↑(x ⬝ᵥ y):ℂ) := by
    rw [dotProduct_comm x y]
    simp [asComplex,dotProduct]
  rw [form,outer,vecMulVec_mulVec,e,dotProduct_smul,k]
  change ((↑(x ⬝ᵥ y):ℂ) * ↑(x ⬝ᵥ y)).re = _
  rw [← Complex.ofReal_mul,Complex.ofReal_re,sq]

theorem real_norm (x : V → ℝ) : (form 1 (asComplex x)).re = ∑ v, x v ^ 2 := by
  simp [form,asComplex,dotProduct,Complex.re_sum,sq]


def hit (u v : V) : ℝ := if v = u then 1 else 0

def atom (p : V) (c : M → V) (a b : ℝ) (w : Option M) (u : V) :=
  a*hit p u + b*proj w (fun j => hit (c j) u)

def play (p : V) (c : M → V) (a b : ℝ) (w : Option M) :=
  outer (asComplex (atom p c a b w))

theorem atom_apply (p : V) (c : M → V) (a b : ℝ) (w : Option M) (x : V → ℝ) :
    atom p c a b w ⬝ᵥ x = a*x p + b*proj w (fun j => x (c j)) := by
  unfold dotProduct atom proj
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,Finset.sum_mul]
  rw [sum_comm (f:=fun u j => direction w j * (hit (c j) u * x u))]
  simp [hit]

omit [Fintype V] in
theorem atom_self (p : V) (c : M → V) (a b : ℝ) (w : Option M)
    (h : Function.Injective c) (f : ∀ j, p ≠ c j) :
    atom p c a b w p = a ∧ ∀ j, atom p c a b w (c j) = b*direction w j := by
  constructor
  · simp [atom,proj,hit,f]
  intro j
  simp [atom,proj,hit,h.eq_iff,(f j).symm]

omit [DecidableEq V] in
theorem real_trace (x : V → ℝ) : (outer (asComplex x)).trace.re = x ⬝ᵥ x := by
  simp [outer,asComplex,trace_vecMulVec,dotProduct,Complex.re_sum]

theorem atom_square [Nonempty M] (p : V) (c : M → V) (a b : ℝ) (w : Option M)
    (h : Function.Injective c) (f : ∀ j, p ≠ c j) :
    (play p c a b w).trace.re = a^2+b^2 := by
  obtain ⟨e,g⟩ := atom_self p c a b w h f
  rw [play,real_trace,atom_apply,e]
  simp only [proj,g,mul_left_comm (direction w _) b,← sq,← mul_sum,mass]
  ring

theorem pad_square (p : V) (c : M → V) (a : ℝ) (w : Option M) :
    (play p c a 0 w).trace.re = a^2 := by
  rw [play,real_trace,atom_apply]
  simp [atom,hit,sq]

end Deletion

#print axioms Deletion.real_entry
#print axioms Deletion.real_eval
#print axioms Deletion.real_norm
#print axioms Deletion.atom_apply
#print axioms Deletion.atom_self
#print axioms Deletion.real_trace
#print axioms Deletion.atom_square
#print axioms Deletion.pad_square
