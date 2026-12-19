import OuterRead
import TreeSpectrum

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Mat ι}
    {f : Mat ι × ℂ → ℂ} {n : ℕ} {t : ℝ}
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {p : ∀ i, Law (J i)} {u : ∀ i, J i → Mat ι}

variable {z : ℂ}

/-- If every pure readout is the same, averaging any number of independent
slots preserves it. No assumptions about the evaluation point are needed. -/
theorem Stage.constant_read (s : Stage n f) (e : ∀ i j, (u i j).PosSemidef)
    (l : List I) (d : l.Nodup)
    (h : ∀ w : ∀ i, J i, read (addList (l.map (takeAt u w)) f) H = z) :
    read (addList (l.map (means p u)) f) H = z := by
  induction l generalizing f with
  | nil => exact h (fun i => (p i).ne.some)
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    have r := psd_means p e l
    have g (j) : read (advance (u i j) (addList (l.map (means p u)) f)) H = z := by
      rw [← s.pass r]
      apply ih (s.next (e i j)) b
      intro w
      let w' := Function.update w i j
      have q : l.map (takeAt u w') = l.map (takeAt u w) := by
        refine List.map_congr_left fun i' hi => ?_
        have n : i' ≠ i := fun t => a (t ▸ hi)
        simp [takeAt,w',Function.update_of_ne n]
      have k := h w'
      rw [List.map_cons,q,add_cons,show takeAt u w' i = u i j by simp [takeAt,w']] at k
      rw [s.pass (psd_take e l w)]
      exact k
    let F := addList (l.map (means p u)) f
    have v (j) : read (partialAt (u i j) F) H = read F H - z := by
      have k : read (advance (u i j) F) H = z := g j
      rw [read_step] at k
      rw [← k,sub_sub_cancel]
    rw [List.map_cons,add_cons,read_step,means,Law.mean,(s.run r).slots.parts]
    change read F H - ∑ j, ((p i).w j:ℂ) * read (partialAt (u i j) F) H = _
    simp only [v,← sum_mul,← Complex.ofReal_sum,(p i).total,Complex.ofReal_one,one_mul,
      sub_sub_cancel]

theorem same_mixed [Fintype I] [Nonempty ι]
    (r : ∀ i j, ∃ x : ι → ℂ, u i j = outer x)
    (k : ∀ w : ∀ i, J i, (H - ∑ i, takeAt u w i).det = z) :
    read (addList (univ.toList.map (means p u)) deltaForm) H = z := by
  obtain ⟨n,d⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=ι))
  have e (i j) : (u i j).PosSemidef := by
    obtain ⟨x,v⟩ := r i j
    rw [v]
    exact outer_pos _
  apply (start d).constant_read e _ (nodup_toList _)
  intro w
  rw [list_outer_read d _ (by
    intro A h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact r i _),sum_map_toList]
  exact k w

/-- Each selection has exactly the mixed characteristic polynomial. -/
theorem Coherent.mixed {D M V I N : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
    [Nonempty M] [DecidableEq V] [Fintype N] [Nonempty N] {L : ℕ}
    {T : Fork D M V I L} (h : Coherent T) {a b : ℝ}
    (g : Fintype.card D * a^2 + b^2 / Fintype.card M ≤ 1)
    (w : I ⊕ (V × N) → Option M) (z : ℂ) :
    read (addList (univ.toList.map (means (fun _ => uniform _) (padded N T a b)))
      deltaForm) (z • (1 : Mat V)) = (z • (1 : Mat V) - treeMatrix N T a b w).det := by
  let _ : Nonempty V := ⟨T.root⟩
  apply same_mixed
  · intro i j
    obtain ⟨x,q⟩ := padded_real T a b i j
    exact ⟨asComplex x,q⟩
  intro y
  exact (h.isospectral g y z).trans (h.isospectral g w z).symm

end Deletion

#print axioms Deletion.Stage.constant_read
#print axioms Deletion.same_mixed
#print axioms Deletion.Coherent.mixed
