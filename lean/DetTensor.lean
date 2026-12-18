import Stable

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}

theorem slots_sum {E J : Type} [AddCommGroup E] [Module ℂ E] (S : Finset J)
    {f : J → E → ℂ} (h : ∀ i ∈ S, Slots n (f i)) :
    Slots n (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Slots.zero (E:=E) n)
  | @insert i s e ih =>
    simp only [sum_insert e]
    exact (h _ (mem_insert_self _ _)).add (ih (fun j t => h _ (mem_insert_of_mem t)))

theorem slots_prod {E J : Type} [AddCommGroup E] [Module ℂ E] (S : Finset J)
    (f : J → E →ₗ[ℂ] ℂ) : Slots S.card (fun x => ∏ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Slots.const (E:=E) 1)
  | @insert i s e ih =>
    simp only [prod_insert e,card_insert_of_notMem e]
    exact ih.leg _

def deltaForm (p : Mat ι × ℂ) := p.1.det

def coord (i j : ι) : (Mat ι × ℂ) →ₗ[ℂ] ℂ where
  toFun p := p.1 i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem delta_slots (ι : Type) [Fintype ι] [DecidableEq ι] :
    Slots (Fintype.card ι) (deltaForm (ι:=ι)) := by
  unfold deltaForm
  simp only [Matrix.det_apply']
  apply slots_sum univ (f:=fun σ : Equiv.Perm ι => fun p : Mat ι × ℂ =>
    (↑↑(Equiv.Perm.sign σ) : ℂ) * ∏ i, p.1 (σ i) i)
  intro σ _
  apply Slots.scale
  have h := slots_prod univ (fun i => coord (σ i) i)
  rw [card_univ] at h
  exact h

theorem stable_det : Stable (deltaForm (ι:=ι)) := fun _ h => h.nonsingular

theorem det_ray (u : A.PosDef) (x y : Mat ι × ℂ) (e : x.1 = A) :
    insertDir y deltaForm x = A.det * (A⁻¹ * y.1).trace := by
  let U := A⁻¹ * y.1
  let Q := (1 + (X : ℂ[X]) • U.map (C : ℂ →+* ℂ[X])).det.divX.divX
  have k : ray deltaForm x y =
      C A.det * (1 + X * C U.trace + X * (X * Q)) := by
    apply ray_unique
    intro t
    change _ = (x.1+t • y.1).det
    rw [e,show A+t • y.1 = A*(1+t • U) by
      rw [mul_add,mul_one,Matrix.mul_smul]
      simp [U,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit)]]
    rw [det_mul,det_one_add_smul]
    simp only [eval_mul,eval_C,eval_add,eval_one,eval_X,Q]
    ring
  rw [insertDir,k,coeff_C_mul,coeff_add,coeff_add,coeff_X_mul,coeff_X_mul,coeff_X_mul_zero]
  simp [U,coeff_one]

end Deletion

#print axioms Deletion.slots_sum
#print axioms Deletion.slots_prod
#print axioms Deletion.delta_slots
#print axioms Deletion.stable_det
#print axioms Deletion.det_ray
