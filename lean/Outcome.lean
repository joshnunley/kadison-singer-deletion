import Selector

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open scoped MatrixOrder ComplexOrder

/-- A cap on the ranks of individual outcomes, with no mean-rank assumption. -/
def OutcomeCap (k : ℕ) (ε h : ℝ) :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]
    (J : I → Type) [∀ i, Fintype (J i)] (p : ∀ i, Law (J i)) (u : ∀ i, J i → Mat V),
    (∀ i j, (u i j).PosSemidef) →
    (∀ i j, (u i j).rank ≤ k) →
    (∀ i, (means p u i).trace.re ≤ ε) → (∑ i, means p u i ≤ 1) →
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ h • (1 : Mat V)

theorem Hard.no_outcome {M : Type} [Fintype M] [Nonempty M] {ε h : ℝ} {k : ℕ}
    (a : Hard M ε h) (hk : 1 ≤ k) : ¬ OutcomeCap k ε h := by
  intro z
  obtain ⟨V,I,fv,fi,n,dec,u,x,s,_,t,_,b⟩ := a
  obtain ⟨w,d⟩ := z V I (fun _ => Option M) (fun _ => uniform _) u
    (fun i j => by obtain ⟨v,l⟩ := x i j; rw [l]; exact outer_pos _)
    (fun i j => by
      obtain ⟨v,l⟩ := x i j
      rw [l,outer]
      exact (Matrix.rank_vecMulVec_le _ _).trans hk) t s.le
  exact b w d

theorem optimal_outcomes {k : ℕ} {ε h : ℝ} (hk : 1 ≤ k) (he : 0 < ε) :
    OutcomeCap k ε h ↔ (1+Real.sqrt ε)^2 ≤ h := by
  constructor
  · intro z
    by_contra! g
    obtain ⟨m,d,a⟩ := mss_examples he g
    exact a.no_outcome hk z
  intro g V I fv d n fi J fj p u e _ t s
  obtain ⟨w,a⟩ := choose_isotropic e he.le t s
  exact ⟨w,a.trans (smul_le_smul_of_nonneg_right g zero_le_one)⟩

theorem three_labels : Hard (Fin 2) (1/2) 2 := by
  apply edge_lower _ (by norm_num) (by norm_num)
  rw [edge,Fintype.card_fin,Nat.cast_ofNat]
  have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1/2) (show (1:ℝ)/2 < 1-(1/2)/2 by norm_num)
  have k := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  nlinarith [Real.sqrt_nonneg (1/2)]

theorem rank_distinction : Universal 2 (1/2) 2 ∧ ¬ OutcomeCap 2 (1/2) 2 := by
  refine ⟨(optimal (m:=1) (by decide) (by norm_num)).mpr ?_,three_labels.no_outcome (by decide)⟩
  rw [show min (1/2:ℝ) (cutoff (1:ℕ)) = cutoff (1:ℕ) by norm_num [cutoff],
    edge_cutoff (by norm_num)]
  norm_num

end Deletion

#print axioms Deletion.Hard.no_outcome
#print axioms Deletion.optimal_outcomes
#print axioms Deletion.three_labels
#print axioms Deletion.rank_distinction
