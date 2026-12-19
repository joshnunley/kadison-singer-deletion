import Deficiency
import FiniteEdge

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
theorem sublist_budget {S : List I} (a : ∀ i, (U i).PosSemidef)
    (t : ∀ i, (U i).trace.re ≤ m) (h : S.Sublist L) :
    (S.map U).sum ≤ (L.map U).sum ∧
    (L.map U).sum.trace.re + (m:ℝ) * S.length ≤
      (S.map U).sum.trace.re + (m:ℝ) * L.length := by
  induction h with
  | slnil => exact ⟨le_rfl,le_rfl⟩
  | cons i _ ih =>
    simp only [List.map_cons,List.sum_cons,trace_add,Complex.add_re,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    exact ⟨ih.1.trans (le_add_of_nonneg_left (a i).nonneg), by linarith [ih.2,t i]⟩
  | cons_cons i _ ih =>
    simp only [List.map_cons,List.sum_cons,trace_add,Complex.add_re,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    exact ⟨add_le_add le_rfl ih.1, by linarith [ih.2]⟩

theorem fits_of_trace (a : ∀ i, (U i).PosSemidef)
    (t : ∀ i, (U i).trace.re ≤ m) (e : R + (L.map U).sum = 1) : RankFits m 0 R U L := by
  intro S h
  obtain ⟨v,b⟩ := sublist_budget a t h
  have g := trace_cap ((add_le_add (le_refl R) v).trans_eq e)
  have q := congrArg (fun X : Mat ι => X.trace.re) e
  simp only [trace_add,Complex.add_re,trace_one,Complex.natCast_re] at g q
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  linarith

theorem fits_above (hm : 0 < m) (a : ∀ i, (U i).PosSemidef)
    (r : ∀ i, (U i).rank ≤ m+1) (e : Fintype.card ι = n+1)
    (v : R.PosSemidef) (z : RankFits m 0 R U L) :
    Above (addList (L.map U) deltaForm) (plateau m R U L) := by
  refine ⟨?_,fun K k => (plateau_above hm a r e v k L).1⟩
  have s := (start e).run (psd_map a L)
  have f := deficiency_bound hm a r e v z
  have b := f.pos (by rw [s.height_eq]; exact continuous_realSection _)
  simpa only [height,zero_smul,add_zero] using b

variable [Fintype I] [Nonempty ι]

theorem strict_of_fits (hm : 0 < m) (e : ∀ i j, (u i j).PosSemidef)
    (r : ∀ i, (means p u i).rank ≤ m+1) (s : ∑ i, means p u i ≤ 1)
    (z : RankFits m 0 (1 - ∑ i, means p u i) (means p u) univ.toList) :
    ∃ b : ℝ, b < (m:ℝ)+1 ∧ ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ b • (1 : Mat ι) := by
  obtain ⟨n,d⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=ι))
  have a (i) : (means p u i).PosSemidef := (p i).semidefinite (e i)
  have h := fits_above hm a r d (Matrix.le_iff.mp s) z
  simp only [plateau,sum_map_toList,sub_add_cancel,Nat.cast_add,Nat.cast_one] at h
  let B := barrier (addList (univ.toList.map (means p u)) deltaForm)
    (((m:ℝ)+1) • (1 : Mat ι)) 1
  let t := 1/(1 + |B|)
  have ht : 0 < t := by unfold t; positivity
  have q : t * B ≤ 1 := by
    unfold t
    rw [div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
    exact (le_abs_self B).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨(m:ℝ)+1-t,sub_lt_self _ ht,?_⟩
  rw [sub_smul]
  exact select_retreat (PosSemidef.one.smul (by positivity)).isHermitian e
    PosSemidef.one ht.le h q

/-- This includes the entire interval from the cutoff through m, endpoints included. -/
theorem strict_plateau (hm : 0 < m) (e : ∀ i j, (u i j).PosSemidef)
    (r : ∀ i, (means p u i).rank ≤ m+1) (s : ∑ i, means p u i ≤ 1)
    (h : ∀ i, (means p u i).trace.re ≤ m) :
    ∃ b : ℝ, b < (m:ℝ)+1 ∧ ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ b • (1 : Mat ι) := by
  apply strict_of_fits hm e r s
  exact fits_of_trace (fun i => (p i).semidefinite (e i)) h
    (by rw [sum_map_toList,sub_add_cancel])

theorem finite_strict {ε : ℝ} (hm : 0 < m) (he : 0 < ε) (v : ε ≤ m)
    (e : ∀ i j, (u i j).PosSemidef)
    (r : ∀ i, (means p u i).rank ≤ m+1) (s : ∑ i, means p u i ≤ 1)
    (h : ∀ i, (means p u i).trace.re ≤ ε) :
    ∃ b : ℝ, b < edge m (min ε (cutoff m)) ∧
      ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ b • (1 : Mat ι) := by
  rcases lt_or_ge ε (cutoff m) with d|d
  · rw [min_eq_left d.le]
    obtain ⟨a,t,y,_,_,_,g⟩ := choose_rank_finite hm he d e r h s
    exact ⟨_,sub_lt_self _ (by positivity : 0 < a / Fintype.card ι),g⟩
  rw [min_eq_right d,edge_cutoff (by positivity)]
  exact strict_plateau hm e r s (fun i => (h i).trans v)

end Deletion

#print axioms Deletion.sublist_budget
#print axioms Deletion.fits_of_trace
#print axioms Deletion.fits_above
#print axioms Deletion.strict_of_fits
#print axioms Deletion.strict_plateau
#print axioms Deletion.finite_strict
