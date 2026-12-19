import Wave

noncomputable section
open scoped Classical
open Finset Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
namespace Deletion

variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ} {T : Fork D M V I L}

def branch (x : Nodes D M V → ℝ) (i : D) (j : M) (v : V) := x (.inr (i,j,v))
def branchLabels (w : Items D M I → Option M) (i : D) (j : M) (k : I) :=
  w (.inr (i,j,k))

theorem branch_dot (x y : Nodes D M V → ℝ) :
    x ⬝ᵥ y = x (.inl ()) * y (.inl ()) + ∑ i, ∑ j, branch x i j ⬝ᵥ branch y i j := by
  simp only [dotProduct,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_prod_type,branch]

theorem branch_song [Nonempty D] [Nonempty M] (T : Fork D M V I L) (a b : ℝ)
    (w : Items D M I → Option M) (x y : Nodes D M V → ℝ) :
    song (graft T) a b w x y =
      (∑ i, wave a b (x (.inl ())) (y (.inl ())) (w (.inl i))
        (fun j => branch x i j T.root) (fun j => branch y i j T.root)) +
      ∑ i, ∑ j, song T a b (branchLabels w i j) (branch x i j) (branch y i j) := by
  simp only [song,Fintype.sum_sum_type,Fintype.sum_prod_type,graft,par,kid,branch,branchLabels]

/-- A root-fixing change of coordinates, common to every choice of a and b. -/
def Coherent (T : Fork D M V I L) :=
  ∀ w : I → Option M, ∃ C : (V → ℝ) → (V → ℝ),
    (∀ x, C x T.root = x T.root) ∧ (∀ x y, C x ⬝ᵥ C y = x ⬝ᵥ y) ∧
    ∀ a b x y, song T a b (fun _ => none) (C x) (C y) = song T a b w x y

theorem coherent_seed (D M : Type) [Fintype D] [Fintype M] : Coherent (seed D M) := by
  intro w
  exact ⟨id,fun _ => rfl,fun _ _ => rfl,by simp [song]⟩

theorem Coherent.grow [Nonempty D] [Nonempty M] (h : Coherent T) : Coherent (graft T) := by
  intro w
  choose C fixes iso norm using fun i j => h (branchLabels w i j)
  let Z (x : Nodes D M V → ℝ) (i : D) (j : M) := C i j (branch x i j)
  let W (i : D) := w (.inl i)
  let F (x : Nodes D M V → ℝ) : Nodes D M V → ℝ :=
    Sum.elim (fun _ => x (.inl ())) (fun p => mixRows (W p.1) (Z x p.1) p.2.1 p.2.2)
  have front (x : Nodes D M V → ℝ) (i : D) :
      (fun j => branch (F x) i j T.root) = rotateLabel (W i) (fun j => branch x i j T.root) := by
    change rotateLabel (W i) (fun j => C i j (branch x i j) T.root) = _
    simp only [fixes]
  refine ⟨F,fun _ => rfl,?_,?_⟩
  · intro x y
    rw [branch_dot,branch_dot x y]
    refine congrArg (_ + ·) (sum_congr rfl (fun i _ => ?_))
    exact (mixed_dot (W i) (Z x i) (Z y i)).trans
      (sum_congr rfl fun j _ => iso i j _ _)
  intro a b x y
  rw [branch_song,branch_song T a b w]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [front,front]
    exact root_wave a b _ _ _ _ _
  exact sum_congr rfl fun i _ => (mixed_song T a b (fun _ => none) (W i) (Z x i) (Z y i)).trans
    (sum_congr rfl fun j _ => norm i j _ _ _ _)

theorem coherent_levels (D M : Type) [Fintype D] [Fintype M] [Nonempty D] [Nonempty M]
    (L : ℕ) : ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I)
      (T : Fork D M V I L), Coherent T := by
  induction L with
  | zero => exact ⟨Unit,Empty,inferInstance,inferInstance,seed D M,coherent_seed D M⟩
  | succ L ih =>
    obtain ⟨V,I,_,_,T,h⟩ := ih
    exact ⟨Nodes D M V,Items D M I,inferInstance,inferInstance,graft T,h.grow⟩

end Deletion

#print axioms Deletion.branch_dot
#print axioms Deletion.branch_song
#print axioms Deletion.coherent_seed
#print axioms Deletion.Coherent.grow
#print axioms Deletion.coherent_levels
