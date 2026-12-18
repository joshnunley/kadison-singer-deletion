import Law

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {p : ∀ i, Law (J i)} {u : ∀ i, J i → Mat ι}

def means (p : ∀ i, Law (J i)) (u : ∀ i, J i → Mat ι) (i : I) := (p i).mean (u i)

def takeAt (u : ∀ i, J i → Mat ι) (w : ∀ i, J i) (i : I) := u i (w i)

omit [Fintype ι] [DecidableEq ι] in
theorem psd_means (p : ∀ i, Law (J i)) (e : ∀ i j, (u i j).PosSemidef) (l : List I) :
    PositiveList (l.map (means p u)) := by
  exact psd_map (fun i => (p i).semidefinite (e i)) l

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (J i)] in
theorem psd_take (e : ∀ i j, (u i j).PosSemidef) (l : List I) (w : ∀ i, J i) :
    PositiveList (l.map (takeAt u w)) := by
  exact psd_map (fun i => e i (w i)) l

theorem Stage.select (s : Stage n f) (m : H.IsHermitian) (e : ∀ i j, (u i j).PosSemidef)
    (l : List I) (d : l.Nodup) (h : Above (addList (l.map (means p u)) f) H) :
    ∃ w : ∀ i, J i, Above (addList (l.map (takeAt u w)) f) H := by
  induction l generalizing f with
  | nil => exact ⟨fun i => (p i).ne.some,h⟩
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    have r := psd_means p e l
    obtain ⟨j,k⟩ := (s.run r).draw m (p i) (e i) h
    rw [← s.pass r] at k
    obtain ⟨w,t⟩ := ih (s.next (e i j)) b k
    let w' := Function.update w i j
    have g : l.map (takeAt u w') = l.map (takeAt u w) := by
      refine List.map_congr_left fun i' hi => ?_
      have n : i' ≠ i := fun q => a (q ▸ hi)
      simp [takeAt,w',Function.update_of_ne n]
    refine ⟨w',?_⟩
    rw [List.map_cons,g,add_cons,show takeAt u w' i = u i j by simp [takeAt,w']]
    rw [s.pass (psd_take e l w)] at t
    exact t

end Deletion

#print axioms Deletion.psd_means
#print axioms Deletion.psd_take
#print axioms Deletion.Stage.select
