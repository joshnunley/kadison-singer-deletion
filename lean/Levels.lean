import Graft

noncomputable section
open scoped Classical
open Finset
namespace Deletion

variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ}

/-- Each of the D root items has M disjoint copies of the preceding tree.
The simplex coordinates give the weights of the copies in the test vector. -/
def graft [Nonempty D] [Nonempty M] (T : Fork D M V I L) :
    Fork D M (Nodes D M V) (Items D M I) (L+1) where
  root := .inl ()
  parent := par T
  child := kid T
  distinct := distinct_graft T
  apart := separate T
  outgoing := out_graft T
  incoming := in_graft T
  test w := by
    choose x root mass parents step using fun i j => T.test (fun k => w (.inr (i,j,k)))
    let v (i : D) := w (.inl i)
    refine ⟨amplify v x,rfl,?_,?_,?_⟩
    · rw [amp_mass v x mass,Nat.cast_add,Nat.cast_one]
      ring
    · rw [amp_parent T v x parents,Nat.cast_add,Nat.cast_one]
      ring
    rintro (i|⟨i,j,k⟩) l
    · simp [kid,par,amplify,root,v]
    simp only [kid,par,amplify,step i j k]
    ring

theorem levels (D M : Type) [Fintype D] [Fintype M] [Nonempty D] [Nonempty M] (L : ℕ) :
    ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I), Nonempty (Fork D M V I L) := by
  induction L with
  | zero => exact ⟨Unit,Empty,inferInstance,inferInstance,⟨seed D M⟩⟩
  | succ L ih =>
    obtain ⟨V,I,_,_,⟨T⟩⟩ := ih
    exact ⟨Nodes D M V,Items D M I,inferInstance,inferInstance,⟨graft T⟩⟩

end Deletion

#print axioms Deletion.levels
