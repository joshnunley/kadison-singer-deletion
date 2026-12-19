import Parameters

noncomputable section
open scoped Classical
open Finset Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
namespace Deletion

variable {D M : Type} [DecidableEq D] [Fintype D] [Fintype M] [Nonempty D] [Nonempty M]

/-- The common coordinate is "none". Each item has a private copy of M. -/
def starFrame (D M : Type) [DecidableEq D] [Fintype M] (a b : ℝ) (i : D) :=
  play (V:=Option (D × M)) none (fun j : M => some (i,j)) a b

omit [Nonempty D] in
theorem star_identity {a b : ℝ} (ha : (Fintype.card D:ℝ) * a^2 = 1)
    (hb : b^2 = Fintype.card M) :
    ∑ i, (uniform (Option M)).mean (starFrame D M a b i) = 1 := by
  have load (v : Option (D × M)) :
      ∑ i : D, loadAt none (fun j : M => some (i,j)) a b v = 1 := by
    cases v with
    | none => simpa [loadAt,hit] using ha
    | some p =>
      rcases p with ⟨i,j⟩
      have e (r : D) (s : M) : hit (some (r,s)) (some (i,j)) =
          if i = r then (if j = s then 1 else 0) else 0 := by
        by_cases z : i = r <;> simp [hit,z]
      simp only [loadAt,e,hb]
      simp [hit]
  ext v u
  simp only [starFrame,play_mean,Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply]
  by_cases k : v = u
  · subst u
    simp only [if_true,asComplex,← Complex.ofReal_sum,load,Complex.ofReal_one]
  simp [k]

omit [Nonempty D] in
theorem star_lower {a b : ℝ} (ha : (Fintype.card D:ℝ) * a^2 = 1)
    (hb : b^2 = Fintype.card M) (w : D → Option M) {h : ℝ}
    (d : h < (Fintype.card M:ℝ)+1) :
    ¬ (∑ i, starFrame D M a b i (w i)) ≤ h • (1 : Mat (Option (D × M))) := by
  let x : Option (D × M) → ℝ := fun v => Option.elim v 1 (fun p => a*b*direction (w p.1) p.2)
  have t (i : D) : ∑ j, (x (some (i,j)))^2 = a^2*b^2 := by
    simp only [x,Option.elim_some,mul_pow,← mul_sum,mass,mul_one]
  have norm : (form 1 (asComplex x)).re = (Fintype.card M:ℝ)+1 := by
    rw [real_norm,Fintype.sum_option,Fintype.sum_prod_type]
    simp only [t,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,ha,one_mul,hb]
    simp [x,add_comm]
  have e (i : D) : (form (starFrame D M a b i (w i)) (asComplex x)).re =
      a^2 * ((Fintype.card M:ℝ)+1)^2 := by
    rw [starFrame,play,real_eval,atom_apply,← mul_pow]
    congr 1
    simp only [proj,x,Option.elim_some,Option.elim_none,mul_left_comm (direction (w i) _) (a*b),
      ← sq,← mul_sum,mass]
    rw [← hb]
    ring
  intro z
  have r := form_le z (asComplex x)
  rw [form_sum,real_form,norm] at r
  simp only [e,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,ha,one_mul] at r
  exact (mul_lt_mul_of_pos_right d (by positivity : (0:ℝ) < Fintype.card M+1)).not_ge
    (by rwa [← sq])

set_option maxHeartbeats 600000 in
/-- One fixed finite example defeats every strictly smaller bound. -/
theorem finite_attainment (M : Type) [Fintype M] [Nonempty M] {ε : ℝ}
    (he : (Fintype.card M:ℝ) < ε) :
    ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (_ : Nonempty V) (_ : DecidableEq V)
      (u : I → Option M → Mat V),
      (∀ i w, ∃ x : V → ℝ, u i w = outer (asComplex x)) ∧
      (∑ i, (uniform (Option M)).mean (u i)) = 1 ∧
      (∀ i, ((uniform (Option M)).mean (u i)).rank ≤ Fintype.card M+1) ∧
      (∀ i, ((uniform (Option M)).mean (u i)).trace.re ≤ ε) ∧
      (∀ i w, (u i w).trace.re = ((uniform (Option M)).mean (u i)).trace.re) ∧
      ∀ (w : I → Option M) (h : ℝ), h < (Fintype.card M:ℝ)+1 →
        ¬ (∑ i, u i (w i)) ≤ h • (1 : Mat V) := by
  obtain ⟨q,hq,d⟩ := padding_count (sub_pos.mpr he)
  let _ : NeZero q := ⟨hq.ne'⟩
  let a := Real.sqrt (1/(q:ℝ))
  let b := Real.sqrt (Fintype.card M)
  have asq : a^2 = 1/(q:ℝ) := Real.sq_sqrt (by positivity)
  have ha : (Fintype.card (Fin q):ℝ) * a^2 = 1 := by
    rw [asq,Fintype.card_fin]; field_simp
  have hb : b^2 = Fintype.card M := Real.sq_sqrt (by positivity)
  refine ⟨Option (Fin q × M),Fin q,inferInstance,inferInstance,inferInstance,inferInstance,
    starFrame (Fin q) M a b,fun _ _ => ⟨_,rfl⟩,star_identity ha hb,
    fun _ => play_rank _ _ _ _,?_,?_,fun w _ k => star_lower ha hb w k⟩
  · intro i
    rw [starFrame,play_trace,asq,hb]
    linarith
  intro i w
  rw [starFrame,play_trace,atom_square _ _ _ _ _ (by simp [Function.Injective]) (by simp)]

end Deletion

#print axioms Deletion.star_identity
#print axioms Deletion.star_lower

#print axioms Deletion.finite_attainment
