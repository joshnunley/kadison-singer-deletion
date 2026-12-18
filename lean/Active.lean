import CompactFactors

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}
variable {n : ℕ} {l c : Fin n → ℝ}
variable {m k : ℕ} {α : ℝ}

def active (l : Fin n → ℝ) := univ.filter (fun i => l i ≠ 0)

theorem Breakdown.pos_of_mem (b : Breakdown p q l c) (i) (e : i ∈ active l) : 0 < l i :=
  (b.pos i).lt_of_ne (Ne.symm (mem_filter.mp e).2)

theorem Breakdown.on_active (b : Breakdown p q l c) (ht : 0 ≤ t) :
    rate p t = ∑ i ∈ active l, l i/(1+t*l i) := by
  rw [b.slope t ht,active]
  symm
  exact sum_filter_of_ne fun i _ e h => e (by simp [h])

/-- Multiplying the barrier by the distance and taking the limit counts
the surviving linear factors, including multiplicities. -/
theorem Breakdown.count (b : Breakdown p q l c) (h : ∀ t : ℝ, 0 < t → t*rate p t ≤ k) :
    (active l).card ≤ k := by
  have a : Tendsto (fun r : ℝ => ∑ i ∈ active l, l i/(r+l i))
      (𝓝[>] 0) (𝓝 ((active l).card : ℝ)) := by
    have g : (∑ _ ∈ active l, (1:ℝ)) = (active l).card := by simp
    rw [← g]
    apply tendsto_finsetSum
    intro i hi
    have e := (b.pos_of_mem i hi).ne'
    have u : Tendsto (fun r : ℝ => l i/(r+l i)) (𝓝[>] 0) (𝓝 (l i/(0+l i))) :=
      tendsto_const_nhds.div (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.continuousAt.tendsto.add tendsto_const_nhds)) (by simpa)
    simpa [e] using u
  refine Nat.cast_le (α:=ℝ) |>.mp (le_of_tendsto a ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  refine le_trans ?_ (h (1/r) (by positivity))
  rw [b.on_active (by positivity),mul_sum]
  refine le_of_eq (sum_congr rfl (fun i hi => ?_))
  have v := b.pos_of_mem i hi
  field_simp

end Deletion

#print axioms Deletion.Breakdown.pos_of_mem
#print axioms Deletion.Breakdown.on_active
#print axioms Deletion.Breakdown.count
