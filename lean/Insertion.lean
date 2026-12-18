import Slot

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial
open scoped ComplexConjugate
variable {E : Type} [AddCommGroup E] [Module ℂ E] {n : ℕ}
    {f g : E → ℂ} {x y a b : E} {l : E →ₗ[ℂ] ℂ} {p q : ℂ[X]}

def insertDir (a : E) (f : E → ℂ) (x : E) := (ray f x a).coeff 1

theorem dir_const (a : E) (c : ℂ) : insertDir a (fun _ => c) = fun _ => 0 := by
  ext x
  simp [insertDir,ray_const]

theorem dir_add (a : E) (h : Slots n f) (k : Slots n g) :
    insertDir a (fun z => f z + g z) = fun x => insertDir a f x + insertDir a g x := by
  ext
  simp only [insertDir,ray_add h k,coeff_add]

theorem dir_sub (a : E) (h : Slots n f) (k : Slots n g) :
    insertDir a (fun z => f z - g z) = fun x => insertDir a f x - insertDir a g x := by
  ext
  simp only [insertDir,ray_sub h k,coeff_sub]

theorem dir_scale (a : E) (c : ℂ) (h : Slots n f) :
    insertDir a (fun z => c * f z) = fun x => c * insertDir a f x := by
  ext
  simp only [insertDir,ray_scale c h,coeff_C_mul]

theorem dir_leg (a : E) (l : E →ₗ[ℂ] ℂ) (h : Slots n f) :
    insertDir a (fun z => l z * f z) = fun x => l a * f x + l x * insertDir a f x := by
  ext
  simp only [insertDir,ray_leg l h,coeff_add,coeff_C_mul,coeff_X_mul,h.coeff_zero]
  ring

theorem Slots.vanish (h : Slots 0 f) (a : E) : insertDir a f = fun _ => 0 := by
  suffices ∀ {n} {f : E → ℂ}, Slots n f → n = 0 → insertDir a f = fun _ => 0 from this h rfl
  intro n f k
  induction k with
  | zero | const => exact fun _ => dir_const _ _
  | add h k ih ik =>
    intro r
    rw [dir_add a h k,ih r,ik r]
    simp
  | scale c h ih =>
    intro r
    rw [dir_scale a c h,ih r]
    simp
  | leg => simp

theorem Slots.dir (h : Slots n f) (a : E) : Slots (n-1) (insertDir a f) := by
  induction h with
  | zero | const => rw [dir_const]; exact .zero _
  | add h k ih ik => rw [dir_add a h k]; exact ih.add ik
  | scale c h ih => rw [dir_scale a c h]; exact ih.scale c
  | @leg n f l h ih =>
    rw [dir_leg a l h]
    apply Slots.add (h.scale (l a))
    cases n with
    | zero => rw [h.vanish a]; simpa only [mul_zero] using (Slots.zero (E:=E) 0)
    | succ n => exact ih.leg l

theorem Slots.dir_linear (h : Slots n f) (x a b : E) (t : ℂ) :
    insertDir (a + t • b) f x = insertDir a f x + t * insertDir b f x := by
  induction h with
  | zero | const => simp [dir_const]
  | add h k ih ik => simp only [dir_add _ h k,ih,ik]; ring
  | scale c h ih => simp only [dir_scale _ c h,ih]; ring
  | leg l h ih => simp only [dir_leg _ l h,map_add,map_smul,smul_eq_mul,ih]; ring

theorem Slots.dir_eval (h : Slots n f) (x a : E) (t : ℂ) :
    (derivative (ray f x a)).eval t = insertDir a f (x+t • a) := by
  have b : ray f (x+t • a) a = (ray f x a).comp (C t + X) := by
    apply ray_unique
    intro s
    rw [eval_comp,eval_add,eval_C,eval_X,h.eval,add_smul,add_assoc]
  rw [insertDir,b]
  have z : ∀ q : ℂ[X], q.coeff 1 = (derivative q).eval 0 := by
    intro q
    simp [← coeff_zero_eq_eval_zero,coeff_derivative]
  rw [z,derivative_comp]
  simp

end Deletion

#print axioms Deletion.dir_const
#print axioms Deletion.dir_add
#print axioms Deletion.dir_sub
#print axioms Deletion.dir_scale
#print axioms Deletion.dir_leg
#print axioms Deletion.Slots.vanish
#print axioms Deletion.Slots.dir
#print axioms Deletion.Slots.dir_linear
#print axioms Deletion.Slots.dir_eval
