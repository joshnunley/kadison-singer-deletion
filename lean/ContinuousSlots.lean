import Stage
import CompactFactors

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial
open scoped ComplexConjugate
variable {E : Type} [AddCommGroup E] [Module ℂ E] {n : ℕ}
    {f g : E → ℂ} {x y a b : E} {l : E →ₗ[ℂ] ℂ} {p q : ℂ[X]}
open Filter Topology
variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [FiniteDimensional ℂ E] [T2Space E]

theorem Slots.cont (h : Slots n f) : Continuous f := by
  induction h with
  | zero | const => exact continuous_const
  | add _ _ ih ik => exact ih.add ik
  | scale _ _ ih => exact continuous_const.mul ih
  | leg l _ ih => exact l.continuous_of_finiteDimensional.mul ih

theorem Slots.joint (h : Slots n f) : Continuous (fun p : E × E => insertDir p.1 f p.2) := by
  induction h with
  | zero => simp only [dir_const]; exact continuous_const
  | const => simp only [dir_const]; exact continuous_const
  | add h k ih ik =>
    simp only [dir_add _ h k]
    exact ih.add ik
  | scale c h ih =>
    simp only [dir_scale _ c h]
    exact continuous_const.mul ih
  | leg l h ih =>
    simp only [dir_leg _ l h]
    have v := l.continuous_of_finiteDimensional
    exact ((v.comp continuous_fst).mul (h.cont.comp continuous_snd)).add
      ((v.comp continuous_snd).mul ih)

theorem Slots.transition {f : E × ℂ → ℂ} (h : Slots n f) (x : E)
    {A : ℕ → E} (e : Tendsto A atTop (𝓝 a)) :
    Converges (fun i => sectionPoly f x (A i)) (sectionPoly f x a) := by
  have g (z : ℂ) : Tendsto (fun i => base (x + z • A i)) atTop (𝓝 (base (x + z • a))) :=
    (tendsto_const_nhds.add (e.const_smul z)).prodMk_nhds tendsto_const_nhds
  constructor
  · intro z
    simp only [h.section_eval,read]
    exact (h.cont.tendsto _).comp (g z)
  intro z
  simp only [h.section_diff,read,partialAt]
  have v : Tendsto (fun i => vec (A i)) atTop (𝓝 (vec a)) := e.prodMk_nhds tendsto_const_nhds
  exact (h.joint.tendsto _).comp (v.prodMk_nhds (g z))

end Deletion

#print axioms Deletion.Slots.cont
#print axioms Deletion.Slots.joint
#print axioms Deletion.Slots.transition
