import Insertion

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial
open scoped ComplexConjugate
variable {E : Type} [AddCommGroup E] [Module ℂ E] {n : ℕ}
    {f g : E → ℂ} {x y a b : E} {l : E →ₗ[ℂ] ℂ} {p q : ℂ[X]}

theorem Slots.dir_zero (h : Slots n f) (x : E) : insertDir 0 f x = 0 := by
  simpa using h.dir_linear x 0 0 1

theorem Slots.dir_plus (h : Slots n f) (x a b : E) :
    insertDir (a+b) f x = insertDir a f x + insertDir b f x := by
  simpa using h.dir_linear x a b 1

theorem Slots.dir_minus (h : Slots n f) (x a b : E) :
    insertDir (a-b) f x = insertDir a f x - insertDir b f x := by
  simpa [sub_eq_add_neg] using h.dir_linear x a b (-1)

theorem Slots.dir_smul (h : Slots n f) (x a : E) (c : ℂ) :
    insertDir (c • a) f x = c * insertDir a f x := by
  simpa [h.dir_zero] using h.dir_linear x 0 a c

theorem Slots.dir_comm (h : Slots n f) (a b : E) :
    insertDir a (insertDir b f) = insertDir b (insertDir a f) := by
  induction h with
  | zero | const => simp only [dir_const]
  | add h k ih ik =>
    rw [dir_add _ h k,dir_add _ h k,dir_add _ (h.dir _) (k.dir _),
      dir_add _ (h.dir _) (k.dir _),ih,ik]
  | scale c h ih =>
    rw [dir_scale _ c h,dir_scale _ c h,dir_scale _ c (h.dir _),dir_scale _ c (h.dir _),ih]
  | @leg n f l h ih =>
    rw [dir_leg _ l h,dir_leg _ l h]
    cases n with
    | zero =>
      simp only [h.vanish,mul_zero,add_zero,dir_scale _ _ h]
    | succ n =>
      rw [dir_add _ (h.scale _) ((h.dir _).leg _),dir_add _ (h.scale _) ((h.dir _).leg _),
        dir_scale _ _ h,dir_scale _ _ h,dir_leg _ l (h.dir _),dir_leg _ l (h.dir _),ih]
      ext
      ring

theorem Slots.high (h : Slots n f) (x a : E) {k : ℕ} (b : n < k) :
    (ray f x a).coeff k = 0 := by
  induction h generalizing k with
  | zero => simp [ray_const]
  | const => simp [ray_const,coeff_C,show k ≠ 0 by omega]
  | add h g ih ik => rw [ray_add h g,coeff_add,ih b,ik b,add_zero]
  | scale c h ih => rw [ray_scale _ h,coeff_C_mul,ih b,mul_zero]
  | @leg n f l h ih =>
    obtain _|k := k
    · omega
    rw [ray_leg l h,coeff_add,coeff_C_mul,coeff_X_mul,coeff_C_mul,
      ih (show n < k+1 by omega),ih (show n < k by omega),mul_zero,mul_zero,add_zero]

theorem Slots.size (h : Slots n f) (x a : E) : (ray f x a).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr (fun _ u => h.high x a u)

theorem Slots.top (h : Slots n f) (x a : E) : (ray f x a).coeff n = f a := by
  induction h with
  | zero | const => simp [ray_const]
  | add h k ih ik => rw [ray_add h k,coeff_add,ih,ik]
  | scale c h ih => rw [ray_scale _ h,coeff_C_mul,ih]
  | leg l h ih =>
    rw [ray_leg l h,coeff_add,coeff_C_mul,h.high _ _ (Nat.lt_succ_self _),
      coeff_X_mul,coeff_C_mul,ih,mul_zero,zero_add]

theorem Slots.second (h : Slots n f) (x a : E) (s : n ≠ 0) :
    (ray f x a).coeff (n-1) = insertDir x f a := by
  induction h with
  | zero => simp [ray_const,dir_const]
  | const => exact False.elim (s rfl)
  | add h k ih ik => rw [ray_add h k,coeff_add,ih s,ik s,dir_add _ h k]
  | scale c h ih => rw [ray_scale _ h,coeff_C_mul,ih s,dir_scale _ _ h]
  | @leg n f l h ih =>
    rw [ray_leg l h,coeff_add,coeff_C_mul,Nat.add_sub_cancel,h.top,dir_leg _ l h]
    cases n with
    | zero => simp only [coeff_X_mul_zero,h.vanish,mul_zero]
    | succ n =>
      specialize ih (by omega)
      rw [Nat.add_sub_cancel] at ih
      rw [coeff_X_mul,coeff_C_mul,ih]

end Deletion

#print axioms Deletion.Slots.dir_zero
#print axioms Deletion.Slots.dir_plus
#print axioms Deletion.Slots.dir_minus
#print axioms Deletion.Slots.dir_smul
#print axioms Deletion.Slots.dir_comm
#print axioms Deletion.Slots.high
#print axioms Deletion.Slots.size
#print axioms Deletion.Slots.top
#print axioms Deletion.Slots.second
