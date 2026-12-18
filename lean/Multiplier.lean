import Infinite
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder
variable {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : HilbertBasis κ ℂ E} {T : E →L[ℂ] E} {ε : ℝ} {F : Finset κ}
variable {f g : κ → ℂ} {a : ℝ}

abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

def Acts (b : HilbertBasis κ ℂ E) (T : Op E) (f : κ → ℂ) :=
  ∀ x i, b.repr (T x) i = f i * b.repr x i

theorem coord_ext (b : HilbertBasis κ ℂ E) {x y : E}
    (h : ∀ i, b.repr x i = b.repr y i) : x = y :=
  b.repr.injective (lp.ext (funext h))

theorem Acts.unique {S : Op E} (u : Acts b S f) (v : Acts b T f) : S = T :=
  ContinuousLinearMap.ext fun x => coord_ext b fun i => (u x i).trans (v x i).symm

theorem scale_bound (h : ∀ i, ‖f i‖ ≤ a) (x : lp (fun _ : κ => ℂ) 2) (i : κ) :
    ‖f i * x i‖ ≤ ‖(a • x : lp (fun _ : κ => ℂ) 2) i‖ := by
  rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((h i).trans (le_abs_self _)) (norm_nonneg _)

def coeffMap (f : κ → ℂ) (a : ℝ) (h : ∀ i, ‖f i‖ ≤ a) :
    lp (fun _ : κ => ℂ) 2 →ₗ[ℂ] lp (fun _ : κ => ℂ) 2 where
  toFun x := ⟨fun i => f i * x i,(lp.memℓp (a • x)).mono' (scale_bound h x)⟩
  map_add' x y := lp.ext (funext fun i => mul_add (f i) (x i) (y i))
  map_smul' c x := lp.ext (funext fun i => mul_left_comm (f i) c (x i))

def multiplier (b : HilbertBasis κ ℂ E) (f : κ → ℂ) (a : ℝ) (h : ∀ i, ‖f i‖ ≤ a) :
    Op E :=
  let L := (coeffMap f a h).mkContinuous ‖a‖ (fun x =>
    (lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0) (y:=a • x) (scale_bound h x)).trans_eq
      (norm_smul a x))
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem multiplier_acts (b : HilbertBasis κ ℂ E) (f : κ → ℂ) (a : ℝ) (h : ∀ i, ‖f i‖ ≤ a) :
    Acts b (multiplier b f a h) f := by
  intro x i
  change b.repr (b.repr.symm (coeffMap f a h (b.repr x))) i = _
  rw [b.repr.apply_symm_apply]
  rfl

end Deletion

#print axioms Deletion.coord_ext
#print axioms Deletion.Acts.unique
#print axioms Deletion.scale_bound
#print axioms Deletion.multiplier_acts
