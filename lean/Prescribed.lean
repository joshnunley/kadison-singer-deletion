import ComplementRank
import FlatFrame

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

open Filter Topology
variable {m d : ℕ} {R : Mat ι} {L : List I} {U : I → Mat ι}

variable [Fintype I] [Nonempty ι]

/-- The outcome spaces and probabilities may vary by item. -/
def AlwaysStrict (m : ℕ) (U : I → Mat ι) :=
  ∀ (J : I → Type) [∀ i, Fintype (J i)] (p : ∀ i, Law (J i)) (u : ∀ i, J i → Mat ι),
    (∀ i j, (u i j).PosSemidef) → means p u = U →
    ∃ b : ℝ, b < (m:ℝ)+1 ∧ ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ b • (1 : Mat ι)

omit [Nonempty ι] in
theorem uniform_requires_test {T : Type} [Fintype T] [Nonempty T] {b : ℝ}
    (e : Fintype.card T = m+1) {u : I → T → Mat ι}
    (r : ∀ i j, (u i j).rank ≤ 1) (a : ∀ i j, (u i j).PosSemidef)
    (f : ∀ i, (uniform T).mean (u i) = U i)
    (w : I → T) (h : b < (m:ℝ)+1) (t : ∑ i, u i (w i) ≤ b • (1 : Mat ι)) :
    RankFits m 0 (1 - ∑ i, U i) U univ.toList := by
  apply necessary_fits (W:=fun i => u i (w i)) (fun i => a i _) _ _ h
  · simpa only [sum_map_toList] using t
  · intro i
    rw [← f i]
    exact missing_rank e _ (r i) _
  rw [sum_map_toList,sub_add_cancel]

/-- The prescribed-means test is equivalent to strict selectability for
every realization. When the test fails even uniform flat frames force equality. -/
theorem alwaysStrict_iff (hm : 0 < m) (a : ∀ i, (U i).PosSemidef)
    (r : ∀ i, (U i).rank ≤ m+1) (s : ∑ i, U i ≤ 1) :
    AlwaysStrict m U ↔ RankFits m 0 (1 - ∑ i, U i) U univ.toList := by
  constructor
  · intro h
    choose v eq _ using fun i => flat_frame (a i) (r i)
    let u (i : I) (j : ZMod (m+1)) := outer (v i j)
    have z (i j) : (u i j).PosSemidef := outer_pos _
    obtain ⟨b,k,w,t⟩ := h (fun _ => ZMod (m+1)) (fun _ => uniform _) u z (funext eq)
    exact uniform_requires_test (ZMod.card _) (fun _ _ => rank_vecMulVec_le _ _) z eq w k t
  intro h J fj p u e eq
  subst U
  exact strict_of_fits hm e r s h

end Deletion

#print axioms Deletion.uniform_requires_test
#print axioms Deletion.alwaysStrict_iff
