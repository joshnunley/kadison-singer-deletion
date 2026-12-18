import Unbounded

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}

omit [DecidableEq ι] in
theorem mean_rank {J : Type} [Fintype J] (p : Law J) (v : J → ι → ℂ) :
    (p.mean fun j => outer (v j)).rank ≤ Fintype.card J := by
  let X : Matrix ι J ℂ := of fun i j => (p.w j : ℂ) * v j i
  let Y : Matrix J ι ℂ := of fun j i => star (v j i)
  have k : (p.mean fun j => outer (v j)) = X*Y := by
    ext i l
    simp [Law.mean,X,Y,Matrix.sum_apply,Matrix.mul_apply,outer,vecMulVec,Complex.real_smul,
      mul_assoc]
  rw [k]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width X)

/-- Uniform lists of length k. The parameter bounds each squared length. -/
def Lists (k : ℕ) (ε h : ℝ) :=
  ∀ (V I J : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]
    [Fintype J] [Nonempty J] (_ : Fintype.card J = k) (v : I → J → V → ℂ),
    (∀ i j, (outer (v i j)).trace.re ≤ ε) →
    (∑ i, (uniform J).mean (fun j => outer (v i j)) ≤ 1) →
    ∃ w : I → J, (∑ i, outer (v i (w i))) ≤ h • (1 : Mat V)

theorem optimal_lists {ε h : ℝ} {m : ℕ} (hm : 0 < m) (he : 0 < ε) :
    Lists (m+1) ε h ↔ edge m (min ε (cutoff m)) ≤ h := by
  constructor
  · intro z
    by_contra! g
    let _ : NeZero m := ⟨hm.ne'⟩
    obtain ⟨V,I,fv,fi,n,d,u,x,s,_,t,e,b⟩ := sharp_examples (Fin m) he (by simpa using g)
    choose v eq using x
    have q : u = fun i w => outer (asComplex (v i w)) := funext fun i => funext (eq i)
    rw [q] at s b t e
    obtain ⟨w,a⟩ := z V I (Option (Fin m)) (by simp) (fun i w => asComplex (v i w))
      (fun i j => (e i j).trans_le (t i)) s.le
    exact b w a
  intro g V I J fv d n fi fj ne e v t s
  apply (optimal hm he).mpr g V I (fun _ => J) (fun _ => uniform J)
    (fun i j => outer (v i j)) (fun _ _ => outer_pos _)
    (fun i => (mean_rank _ (v i)).trans_eq e) _ s
  intro i
  simp only [means,Law.mean,trace_sum,Complex.re_sum,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul]
  exact (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (t i j)
    ((uniform J).pos j).le)).trans_eq (by rw [← sum_mul,(uniform J).total,one_mul])

end Deletion

#print axioms Deletion.mean_rank
#print axioms Deletion.optimal_lists
