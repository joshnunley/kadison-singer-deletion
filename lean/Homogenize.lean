import SlotLaws

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial
open scoped ComplexConjugate
variable {E : Type} [AddCommGroup E] [Module ℂ E] {n : ℕ}
    {f g : E × ℂ → ℂ} {x y a b : E}

def base (x : E) : E × ℂ := (x,1)
def vec (x : E) : E × ℂ := (x,0)

def read (f : E × ℂ → ℂ) (x : E) := f (base x)

def sectionPoly (f : E × ℂ → ℂ) (x a : E) := ray f (base x) (vec a)
def partialAt (a : E) (f : E × ℂ → ℂ) := insertDir (vec a) f

def advance (a : E) (f : E × ℂ → ℂ) (z : E × ℂ) := f z - z.2 * partialAt a f z

theorem Slots.advance (h : Slots (n+1) f) (a : E) : Slots (n+1) (Deletion.advance a f) :=
  h.sub ((h.dir (vec a)).leg (LinearMap.snd ℂ E ℂ))

theorem base_shift (x a : E) (z : ℂ) : base x + z • vec a = base (x + z • a) := by
  simp [base,vec]

theorem Slots.section_eval (h : Slots n f) (x a : E) (z : ℂ) :
    (sectionPoly f x a).eval z = read f (x + z • a) := by
  rw [sectionPoly,h.eval,base_shift,read]

theorem Slots.section_diff (h : Slots n f) (x a : E) (z : ℂ) :
    (derivative (sectionPoly f x a)).eval z = read (partialAt a f) (x + z • a) := by
  rw [sectionPoly,h.dir_eval,base_shift,read,partialAt]

theorem Slots.constant (h : Slots n f) (x a : E) :
    (sectionPoly f x a).eval 0 = read f x := by simp [h.section_eval]

theorem Slots.first (h : Slots n f) (x a : E) :
    (derivative (sectionPoly f x a)).eval 0 = read (partialAt a f) x := by simp [h.section_diff]

theorem read_step (a x : E) (f : E × ℂ → ℂ) :
    read (advance a f) x = read f x - read (partialAt a f) x := by
  simp [read,advance,base]

theorem Slots.read_step_at (h : Slots n f) (x a : E) (t : ℝ) :
    read (Deletion.advance a f) (x+(t:ℂ) • a) = readAt (sectionPoly f x a) t := by
  rw [read_step,readAt,h.section_eval,h.section_diff]

theorem Slots.partial (h : Slots (n+1) f) (b : E) : Slots n (partialAt b f) :=
  h.dir (vec b)

theorem Slots.deriv_step (h : Slots (n+1) f) (a b : E) :
    partialAt b (Deletion.advance a f) = Deletion.advance a (partialAt b f) := by
  let l := LinearMap.snd ℂ E ℂ
  have e := dir_sub (vec b) h ((h.partial a).leg l)
  rw [dir_leg _ l (h.partial a)] at e
  simp only [show l (vec b) = 0 from rfl,zero_mul,zero_add,partialAt,h.dir_comm (vec b) (vec a)] at e
  exact e

theorem Slots.swap (h : Slots (n+1) f) (a b : E) :
    Deletion.advance b (Deletion.advance a f) = Deletion.advance a (Deletion.advance b f) := by
  funext p
  change Deletion.advance a f p - p.2 * partialAt b (Deletion.advance a f) p =
    Deletion.advance b f p - p.2 * partialAt a (Deletion.advance b f) p
  rw [h.deriv_step,h.deriv_step]
  simp only [Deletion.advance,partialAt,h.dir_comm (vec b) (vec a)]
  ring

theorem top_step (a x : E) (f : E × ℂ → ℂ) : advance a f (vec x) = f (vec x) := by
  simp [advance,vec]

theorem Slots.second_step (h : Slots (n+1) f) (a x y : E) :
    insertDir (base x) (Deletion.advance a f) (vec y) =
      insertDir (base (x-a)) f (vec y) := by
  let l := LinearMap.snd ℂ E ℂ
  have e := dir_sub (base x) h ((h.partial a).leg l)
  rw [dir_leg _ l (h.partial a)] at e
  have t : base (x-a) = base x - vec a := by simp [base,vec]
  rw [t,h.dir_minus]
  have k := congrFun e (vec y)
  simp only [show l (base x) = 1 from rfl,show l (vec y) = 0 from rfl,one_mul,
    zero_mul,add_zero] at k
  exact k

end Deletion

#print axioms Deletion.Slots.advance
#print axioms Deletion.base_shift
#print axioms Deletion.Slots.section_eval
#print axioms Deletion.Slots.section_diff
#print axioms Deletion.Slots.constant
#print axioms Deletion.Slots.first
#print axioms Deletion.read_step
#print axioms Deletion.Slots.read_step_at
#print axioms Deletion.Slots.partial
#print axioms Deletion.Slots.deriv_step
#print axioms Deletion.Slots.swap
#print axioms Deletion.top_step
#print axioms Deletion.Slots.second_step
