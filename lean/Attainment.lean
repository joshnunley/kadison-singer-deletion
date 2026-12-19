import StrictChoice
import StarAttain
import Selector

noncomputable section
open scoped Classical MatrixOrder ComplexOrder
open Finset
namespace Deletion

/-- A single finite normalized instance resists every improvement.
The bound used here is the optimal uniform guarantee from "optimal". -/
def Attained (m : ℕ) (ε : ℝ) : Prop :=
  ∃ (V I : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V) (_ : Fintype I)
    (J : I → Type) (_ : ∀ i, Fintype (J i)) (p : ∀ i, Law (J i)) (u : ∀ i, J i → Mat V),
    (∀ i j, (u i j).PosSemidef) ∧ (∀ i, (means p u i).rank ≤ m+1) ∧
    (∀ i, (means p u i).trace.re ≤ ε) ∧ (∑ i, means p u i ≤ 1) ∧
    ∀ (w : ∀ i, J i) (b : ℝ), b < edge m (min ε (cutoff m)) →
      ¬ (∑ i, takeAt u w i) ≤ b • (1 : Mat V)

/-- Exact identity, real vectors and equal lengths within each uniform list. -/
def ListAttained (m : ℕ) (ε : ℝ) : Prop :=
  ∃ (V I : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V) (_ : Fintype I)
    (u : I → Option (Fin m) → Mat V),
    (∀ i j, ∃ x : V → ℝ, u i j = outer (asComplex x)) ∧
    (∑ i, (uniform _).mean (u i)) = 1 ∧
    (∀ i j, (u i j).trace.re = ((uniform _).mean (u i)).trace.re) ∧
    (∀ i, ((uniform _).mean (u i)).trace.re ≤ ε) ∧
    ∀ (w : I → Option (Fin m)) (b : ℝ), b < edge m (min ε (cutoff m)) →
      ¬ (∑ i, u i (w i)) ≤ b • (1 : Mat V)

variable {m : ℕ} {ε : ℝ}

theorem ListAttained.general (h : ListAttained m ε) : Attained m ε := by
  obtain ⟨V,I,fv,dv,nv,fi,u,v,s,_,t,g⟩ := h
  refine ⟨V,I,fv,dv,nv,fi,fun _ => Option (Fin m),fun _ => inferInstance,
    fun _ => uniform _,u,?_,?_,t,s.le,g⟩
  · intro i j
    obtain ⟨x,e⟩ := v i j
    rw [e]
    exact outer_pos _
  intro i
  choose x e using v i
  rw [means,show u i = (fun j => outer (asComplex (x j))) from funext e]
  simpa using mean_rank (uniform (Option (Fin m))) (fun j => asComplex (x j))

theorem Attained.necessary (hm : 0 < m) (he : 0 < ε) (h : Attained m ε) :
    (m:ℝ) < ε := by
  obtain ⟨V,I,fv,dv,nv,fi,J,fj,p,u,e,r,t,s,g⟩ := h
  by_contra! v
  obtain ⟨b,l,w,a⟩ := finite_strict hm he v e r s t
  exact g w b l a

theorem list_attained_iff (hm : 0 < m) (he : 0 < ε) : ListAttained m ε ↔ (m:ℝ) < ε := by
  refine ⟨fun h => h.general.necessary hm he,fun h => ?_⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨V,I,fv,fi,nv,dv,u,x,s,_,t,e,y⟩ := finite_attainment (Fin m) (ε:=ε) (by simpa using h)
  refine ⟨V,I,fv,dv,nv,fi,u,x,s,e,t,?_⟩
  rw [min_eq_right ((cutoff_le (by positivity)).trans h.le),edge_cutoff (by positivity)]
  simpa using y

theorem attained_iff (hm : 0 < m) (he : 0 < ε) : Attained m ε ↔ (m:ℝ) < ε :=
  ⟨Attained.necessary hm he,fun h => ((list_attained_iff hm he).mpr h).general⟩

end Deletion

#print axioms Deletion.ListAttained.general
#print axioms Deletion.Attained.necessary
#print axioms Deletion.list_attained_iff
#print axioms Deletion.attained_iff
