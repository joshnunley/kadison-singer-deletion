import Tune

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
variable [Fintype I] [Nonempty ι] {a b ε : ℝ}

theorem choose_rank {m : ℕ} (hm : 0 < m) (he : 0 < ε)
    (e : ∀ i j, (u i j).PosSemidef)
    (r : ∀ i, (means p u i).rank ≤ m+1)
    (h : ∀ i, (means p u i).trace.re ≤ ε) (s : ∑ i, means p u i ≤ 1) :
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ edge m (min ε (cutoff m)) • (1 : Mat ι) := by
  obtain ⟨a,t,ha,g,l,b,d⟩ := tune hm he
  rw [← d]
  suffices z : ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ ((a+0)+t) • (1 : Mat ι) by simpa using z
  apply finite_limit
    (f:=fun w _ => ∑ i, takeAt u w i)
    (g:=fun δ => ((a+δ)+t) • (1 : Mat ι))
    (fun _ => continuous_const) (by fun_prop)
  intro δ hd
  have v : 0 < a+δ := by positivity
  have k (i) : Fee m t (((a+δ) • (1 : Mat ι))⁻¹ * means p u i).trace.re := by
    rw [at_scalar v,Fee,← mul_div_assoc,div_le_iff₀ v]
    refine (mul_le_mul_of_nonneg_left (h i)
      (mul_nonneg g.pos.le (sub_nonneg.mpr g.bound))).trans (b.trans ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd.le)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr l))
  obtain ⟨w,q⟩ := rank_envelope (PosDef.one.smul v) e (fun _ => g) r k
  rw [← Finset.smul_sum] at q
  rw [add_smul]
  exact ⟨w,q.trans (add_le_add_right (smul_le_smul_of_nonneg_left s g.pos.le) _)⟩

/-- The guarantee for all finite dimensions, supports, probabilities and PSD outcomes. -/
def Universal (k : ℕ) (ε h : ℝ) :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]
    (J : I → Type) [∀ i, Fintype (J i)] (p : ∀ i, Law (J i)) (u : ∀ i, J i → Mat V),
    (∀ i j, (u i j).PosSemidef) →
    (∀ i, (means p u i).rank ≤ k) →
    (∀ i, (means p u i).trace.re ≤ ε) → (∑ i, means p u i ≤ 1) →
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ h • (1 : Mat V)

theorem optimal {m : ℕ} {h : ℝ} (hm : 0 < m) (he : 0 < ε) :
    Universal (m+1) ε h ↔ edge m (min ε (cutoff m)) ≤ h := by
  constructor
  · intro z
    by_contra! g
    let _ : NeZero m := ⟨hm.ne'⟩
    obtain ⟨V,I,fv,fi,n,d,u,x,s,r,t,_,b⟩ := sharp_examples (Fin m) he (by simpa using g)
    rw [Fintype.card_fin] at r
    obtain ⟨w,a⟩ := z V I (fun _ => Option (Fin m)) (fun _ => uniform _) u
      (fun i j => by obtain ⟨v,l⟩ := x i j; rw [l]; exact outer_pos _) r t s.le
    exact b w a
  intro g V I fv d n fi J fj p u e r t s
  obtain ⟨w,a⟩ := choose_rank hm he e r t s
  exact ⟨w,a.trans (smul_le_smul_of_nonneg_right g zero_le_one)⟩

end Deletion

#print axioms Deletion.choose_rank
#print axioms Deletion.optimal
