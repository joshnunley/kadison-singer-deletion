import StrictChoice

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

omit [DecidableEq ι] in
theorem rank_join (A B : Mat ι) : (A+B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank,Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [DecidableEq ι] in
theorem rank_sum_bound {T : Type} (f : T → Mat ι) (g : ∀ i, (f i).rank ≤ 1) (s : Finset T) :
    (∑ i ∈ s, f i).rank ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [sum_insert h,card_insert_of_notMem h]
    exact (rank_join _ _).trans (by have := g i; omega)

omit [DecidableEq ι] in
theorem missing_rank {T : Type} [Fintype T] [Nonempty T] (h : Fintype.card T = m+1)
    (f : T → Mat ι) (g : ∀ i, (f i).rank ≤ 1) (j : T) :
    (((m+1:ℕ):ℝ) • (uniform T).mean f - f j).rank ≤ m := by
  have z : ((m+1:ℕ):ℝ) • (uniform T).mean f = ∑ i, f i := by
    rw [Law.mean,Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    simp only [smul_smul,uniform,h,mul_inv_cancel₀ (by positivity : ((m+1:ℕ):ℝ) ≠ 0),one_smul]
  rw [z,← sum_erase_eq_sub (mem_univ j)]
  refine (rank_sum_bound f g _).trans ?_
  rw [card_erase_of_mem (mem_univ _),card_univ,h,Nat.add_sub_cancel]

omit [DecidableEq ι] in
theorem cover_complement {W : I → Mat ι} (a : ∀ i, (W i).PosSemidef)
    (r : ∀ i, (((m+1:ℕ):ℝ) • U i - W i).rank ≤ m) {S : List I}
    (h : S.Sublist L) :
    ∃ E : Mat ι, E.rank + m*S.length ≤ m*L.length ∧
      ((m+1:ℕ):ℝ) • (L.map U).sum - (L.map W).sum ≤
        ((m+1:ℕ):ℝ) • (S.map U).sum + E := by
  induction h with
  | slnil => exact ⟨0,by simp⟩
  | cons i _ ih =>
    obtain ⟨E,y,b⟩ := ih
    refine ⟨((m+1:ℕ):ℝ) • U i - W i + E,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]
      exact (Nat.add_le_add_right (rank_join _ _) _).trans (by have := r i; omega)
    simp only [List.map_cons,List.sum_cons,smul_add,add_sub_add_comm]
    rw [add_left_comm]
    exact add_le_add le_rfl b
  | cons_cons i _ ih =>
    obtain ⟨E,y,b⟩ := ih
    refine ⟨E,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_succ]; omega
    simp only [List.map_cons,List.sum_cons,smul_add,add_sub_add_comm,add_assoc]
    exact add_le_add (sub_le_self _ (a i).nonneg) b

theorem necessary_fits {W : I → Mat ι} {b : ℝ} (a : ∀ i, (W i).PosSemidef)
    (r : ∀ i, (((m+1:ℕ):ℝ) • U i - W i).rank ≤ m)
    (e : R + (L.map U).sum = 1) (h : b < (m:ℝ)+1)
    (s : (L.map W).sum ≤ b • (1 : Mat ι)) : RankFits m 0 R U L := by
  intro S l
  obtain ⟨E,y,z⟩ := cover_complement a r l
  let k := ((m+1:ℕ):ℝ)
  have hp : 0 < k - b := sub_pos.mpr (by simpa [k] using h)
  have t : (k-b) • (1 : Mat ι) ≤ k • (R + (S.map U).sum) + E := by
    rw [sub_smul,smul_add,add_assoc]
    refine (sub_le_sub le_rfl s).trans ?_
    conv_lhs => lhs; rhs; rw [← e]
    rw [smul_add,add_sub_assoc]
    exact add_le_add le_rfl z
  have q := (PosDef.one.smul hp).add_posSemidef (Matrix.le_iff.mp t)
  rw [add_sub_cancel] at q
  have g := rank_join (k • (R + (S.map U).sum)) E
  rw [rank_of_isUnit _ q.isUnit,← Complex.coe_smul,
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (by unfold k; positivity))] at g
  omega

end Deletion

#print axioms Deletion.rank_join
#print axioms Deletion.rank_sum_bound
#print axioms Deletion.missing_rank
#print axioms Deletion.cover_complement
#print axioms Deletion.necessary_fits
