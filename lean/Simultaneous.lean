import Corner

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder
variable {κ E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : HilbertBasis κ ℂ E} {T : E →L[ℂ] E} {ε : ℝ} {F : Finset κ}

theorem consistent {R : Type} [Fintype R] [TopologicalSpace R] [DiscreteTopology R]
    (P : Finset κ → (κ → R) → Prop)
    (d : ∀ F G, F ⊆ G → ∀ w, P G w → P F w)
    (e : ∀ F v w, (∀ i ∈ F, v i = w i) → P F v → P F w)
    (h : ∀ F, ∃ w, P F w) : ∃ w, ∀ F, P F w := by
  let S (F : Finset κ) := {w | P F w}
  have c (F : Finset κ) : IsClosed (S F) := by
    let r : (κ → R) → F → R := fun w i => w i
    have z : Continuous r := continuous_pi fun i => continuous_apply (i : κ)
    have l : S F = r ⁻¹' (r '' S F) := by
      refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
      rintro w ⟨v,p,a⟩
      exact e F v w (fun i m => congrFun a ⟨i,m⟩) p
    rw [l]
    exact (Set.toFinite _).isClosed.preimage z
  have u : Directed (· ⊇ ·) S := fun F G =>
    ⟨F ∪ G,fun _ t => d F _ subset_union_left _ t,fun _ t => d G _ subset_union_right _ t⟩
  obtain ⟨w,p⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S u h (fun F => (c F).isCompact) c
  exact ⟨w,Set.mem_iInter.mp p⟩

def Fits (b : HilbertBasis κ ℂ E) (T : E →L[ℂ] E) (ε : ℝ)
    (F : Finset κ) (w : κ → Colors ε) :=
  ∀ (j : Colors ε) (x : E), (∀ i, b.repr x i ≠ 0 → i ∈ F ∧ j = w i) →
    |(⟪x,T x⟫_ℂ).re| ≤ ε * ‖x‖^2

theorem synthesis_eq (b : HilbertBasis κ ℂ E) (F : Finset κ) (x : E)
    (h : ∀ i, b.repr x i ≠ 0 → i ∈ F) : synthesis b F (fun i => b.repr x i) = x := by
  refine (Finset.sum_coe_sort F (fun i => b.repr x i • b i)).trans ?_
  have e := (b.hasSum_repr x).tsum_eq
  rw [tsum_eq_sum (s:=F) (fun i k => by rw [not_not.mp (mt (h i) k),zero_smul])] at e
  exact e

theorem fits_some (h : 0 < ε) (s : ε ≤ 1) (l : -1 ≤ T) (r : T ≤ 1)
    (z : ∀ i, ⟪b i,T (b i)⟫_ℂ = 0) (F : Finset κ) : ∃ w, Fits b T ε F w := by
  have n := colors_ne h
  by_cases g : Nonempty F
  · have a := corner_le b F l
    have d : corner b F (-1) = -1 := by
      rw [← corner_one b F]
      ext i j
      simp [corner,inner_neg_right]
    rw [d] at a
    have c := corner_le b F r
    rw [corner_one] at c
    obtain ⟨v,q⟩ := finite_paving h s a c (fun i => z i)
    let w (i : κ) := if m : i ∈ F then v ⟨i,m⟩ else n.some
    refine ⟨w,fun j x p => ?_⟩
    have t := synthesis_eq b F x (fun i u => (p i u).1)
    have k := q j (fun i => b.repr x i) (fun i u => by simpa [w] using (p i u).2)
    rwa [corner_form,corner_norm b F,t] at k
  refine ⟨fun _ => n.some,fun j x p => ?_⟩
  have t := synthesis_eq b F x (fun i u => (p i u).1)
  have : IsEmpty F := not_nonempty_iff.mp g
  simp [synthesis] at t
  simp [← t]

end Deletion

#print axioms Deletion.consistent
#print axioms Deletion.synthesis_eq
#print axioms Deletion.fits_some
