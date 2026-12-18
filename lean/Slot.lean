import RealSlope

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial
open scoped ComplexConjugate
variable {E : Type} [AddCommGroup E] [Module ℂ E] {n : ℕ}
    {f g : E → ℂ} {x y a b : E} {l : E →ₗ[ℂ] ℂ} {p q : ℂ[X]}

/-- Diagonal evaluation of a sum of products of exactly n linear forms.
A homogeneous coordinate will let us use this calculus even after insertions. -/
inductive Slots {E : Type} [AddCommGroup E] [Module ℂ E] : ℕ → (E → ℂ) → Prop where
  | zero (n : ℕ) : Slots n (fun _ => 0)
  | const (a : ℂ) : Slots 0 (fun _ => a)
  | add {n : ℕ} {f g : E → ℂ} : Slots n f → Slots n g → Slots n (fun x => f x + g x)
  | scale {n : ℕ} {f : E → ℂ} (c : ℂ) : Slots n f → Slots n (fun x => c * f x)
  | leg {n : ℕ} {f : E → ℂ} (l : E →ₗ[ℂ] ℂ) : Slots n f → Slots (n+1) (fun x => l x * f x)

def ray (f : E → ℂ) (x a : E) : ℂ[X] :=
  if h : ∃ p : ℂ[X], ∀ t : ℂ, p.eval t = f (x + t • a) then h.choose else 0

theorem ray_unique {f : E → ℂ} (h : ∀ t : ℂ, p.eval t = f (x + t • a)) : ray f x a = p := by
  have b : ∃ q : ℂ[X], ∀ t : ℂ, q.eval t = f (x + t • a) := ⟨p,h⟩
  rw [ray,dif_pos b]
  exact Polynomial.funext (fun t => (b.choose_spec t).trans (h t).symm)

theorem Slots.eval (h : Slots n f) (x a : E) (t : ℂ) :
    (ray f x a).eval t = f (x+t • a) := by
  have w : ∃ p : ℂ[X], ∀ z : ℂ, p.eval z = f (x + z • a) := by
    induction h with
    | zero => exact ⟨0,by simp⟩
    | const a => exact ⟨C a,by simp⟩
    | add _ _ h k =>
      obtain ⟨p,r⟩ := h
      obtain ⟨q,s⟩ := k
      exact ⟨p+q,by simp [r,s]⟩
    | scale c _ h =>
      obtain ⟨p,r⟩ := h
      exact ⟨C c*p,by simp [r]⟩
    | leg l _ h =>
      obtain ⟨p,r⟩ := h
      exact ⟨(C (l x)+X*C (l a))*p,by simp [r]; intro z; exact Or.inl (mul_comm _ _)⟩
  exact (congrArg (Polynomial.eval t) (ray_unique w.choose_spec)).trans (w.choose_spec t)

theorem Slots.coeff_zero (h : Slots n f) (x a : E) :
    (ray f x a).coeff 0 = f x := by rw [coeff_zero_eq_eval_zero,h.eval,zero_smul,add_zero]

theorem Slots.sub (h : Slots n f) (k : Slots n g) : Slots n (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.scale (-1))

theorem ray_const (c : ℂ) (x a : E) : ray (fun _ => c) x a = C c := ray_unique (by simp)

theorem ray_add (h : Slots n f) (k : Slots n g) (x a : E) :
    ray (fun z => f z + g z) x a = ray f x a + ray g x a :=
  ray_unique (by simp [h.eval,k.eval])

theorem ray_sub (h : Slots n f) (k : Slots n g) (x a : E) :
    ray (fun z => f z - g z) x a = ray f x a - ray g x a :=
  ray_unique (by simp [h.eval,k.eval])

theorem ray_scale (c : ℂ) (h : Slots n f) (x a : E) :
    ray (fun z => c * f z) x a = C c * ray f x a :=
  ray_unique (by simp [h.eval])

theorem ray_leg (l : E →ₗ[ℂ] ℂ) (h : Slots n f) (x a : E) :
    ray (fun z => l z * f z) x a = C (l x) * ray f x a + X * (C (l a) * ray f x a) :=
  ray_unique (by simp [h.eval,add_mul,mul_assoc])

end Deletion

#print axioms Deletion.ray_unique
#print axioms Deletion.Slots.eval
#print axioms Deletion.Slots.coeff_zero
#print axioms Deletion.Slots.sub
#print axioms Deletion.ray_const
#print axioms Deletion.ray_add
#print axioms Deletion.ray_sub
#print axioms Deletion.ray_scale
#print axioms Deletion.ray_leg
