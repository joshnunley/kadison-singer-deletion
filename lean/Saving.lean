import Retreat
import Envelope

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

variable [Fintype I] [Nonempty ι]

/-- Finite support includes the endpoint of the interval of strict positivity. -/
theorem select_retreat (m : H.IsHermitian) (e : ∀ i j, (u i j).PosSemidef)
    (a : A.PosSemidef) (ht : 0 ≤ t)
    (h : Above (addList (univ.toList.map (means p u)) deltaForm) H)
    (b : t * barrier (addList (univ.toList.map (means p u)) deltaForm) H A ≤ 1) :
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ H - t • A := by
  obtain ⟨n,d⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=ι))
  have s := start d
  let l : List I := univ.toList
  let z (δ : ℝ) := t / (1 + |δ|)
  suffices q : ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ H - z 0 • A by simpa [z] using q
  apply finite_limit (f:=fun w _ => ∑ i, takeAt u w i) (g:=fun δ => H - z δ • A)
    (fun _ => continuous_const) (by unfold z; fun_prop (disch := intro x; positivity))
  intro δ hd
  have r : 0 ≤ z δ := by unfold z; positivity
  have v := m.sub (a.smul r).isHermitian
  have y := (s.run (psd_means p e l)).retreat m h a r (by
    unfold z
    rw [div_mul_eq_mul_div,div_lt_one (by positivity)]
    exact b.trans_lt (lt_add_of_pos_right _ (abs_pos.mpr hd.ne')))
  obtain ⟨w,f⟩ := s.select v e l (nodup_toList _) y
  have g := read_bound d (psd_take e l w) v f
  simp only [l,sum_map_toList] at g
  exact ⟨w,g⟩

/-- The Loewner correction may depend on the initial matrix and the directions,
but the selection can depend on the desired correction. -/
theorem schedule_saving {τ : I → ℝ} (m : H.PosDef) (e : ∀ i j, (u i j).PosSemidef)
    (b : ∀ i, Available deltaForm H (means p u i) (τ i))
    (a : A.PosSemidef) (ht : 0 ≤ t) (c : t * (H⁻¹ * A).trace.re ≤ 1) :
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ H + ∑ i, τ i • means p u i - t • A := by
  obtain ⟨n,d⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=ι))
  have s := start d
  let l : List I := univ.toList
  have k := (s.propagate m.isHermitian (det_above m) b l).1
  have y := s.passive m.isHermitian (det_above m) a b l
  have v := m.add_posSemidef (psd_map (A:=fun i => τ i • means p u i)
    (fun i => (b i).choose_spec.2.psd.smul (b i).choose_spec.1.pos.le) l).sum
  rw [det_rate m] at y
  have z := select_retreat v.isHermitian e a ht k ((mul_le_mul_of_nonneg_left y ht).trans c)
  simpa only [l,sum_map_toList] using z

theorem rank_saving {τ : I → ℝ} {k : I → ℕ}
    (m : H.PosDef) (e : ∀ i j, (u i j).PosSemidef)
    (g : ∀ i, Step (k i) (τ i)) (r : ∀ i, (means p u i).rank ≤ k i + 1)
    (b : ∀ i, Fee (k i) (τ i) (H⁻¹ * means p u i).trace.re)
    (a : A.PosSemidef) (ht : 0 ≤ t) (c : t * (H⁻¹ * A).trace.re ≤ 1) :
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ H + ∑ i, τ i • means p u i - t • A := by
  refine schedule_saving m e (fun i => ?_) a ht c
  have v := (p i).semidefinite (e i)
  exact ⟨_,g i,v,by rw [det_rate m]; exact b i,start_tail m v (r i)⟩

end Deletion

#print axioms Deletion.select_retreat
#print axioms Deletion.schedule_saving
#print axioms Deletion.rank_saving
