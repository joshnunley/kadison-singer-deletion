import Response

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}
variable {n : ℕ} {l c : Fin n → ℝ}

/-- A common list of factors for the one-variable response and its first
variation. Zero entries of l encode factors lost when a direction is singular. -/
structure Breakdown (p q : ℂ[X]) (l c : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 ≤ l i
  weights : ∀ i, 0 ≤ c i
  shape : ∀ z : ℂ, p.eval z = p.eval 0 * ∏ i, (1+z*(l i:ℂ))
  slope : ∀ t : ℝ, 0 ≤ t → rate p t = ∑ i, l i / (1+t*l i)
  value : ∀ t : ℝ, 0 ≤ t → score p q t = ∑ i, c i / (1+t*l i)
  drop : ∀ t : ℝ, 0 ≤ t → loss p q t = ∑ i, c i * l i / (1+t*l i)^2

theorem Breakdown.cons (b : Breakdown p q l c) (h : Negative p)
    (hr : r < 0) (ha : 0 ≤ a.re) :
    Breakdown ((X-C (r:ℂ))*p) (C a*p+(X-C (r:ℂ))*q)
      (Fin.cons (1/(-r)) l) (Fin.cons (a.re/(-r)) c) := by
  have s : 0 < -r := neg_pos.mpr hr
  have m := hr.ne
  constructor
  · exact Fin.cases (one_div_nonneg.mpr s.le) b.pos
  · exact Fin.cases (div_nonneg ha s.le) b.weights
  · intro z
    simp only [eval_mul,eval_sub,eval_X,eval_C,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [b.shape z]
    have u : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne
    push_cast
    field_simp
    ring
  · intro t ht
    rw [h.rate_step hr ht,Fin.sum_univ_succ,b.slope t ht]
    simp only [Fin.cons_zero,Fin.cons_succ]
    congr 1
    have k : 0 < t-r := by linarith
    rw [show 1+t*(1/(-r)) = (t-r)/(-r) by field_simp; ring]
    field_simp
  · intro t ht
    rw [score_step h hr ht,Fin.sum_univ_succ,b.value t ht]
    simp only [Fin.cons_zero,Fin.cons_succ]
    congr 1
    have k : 0 < t-r := by linarith
    rw [show 1+t*(1/(-r)) = (t-r)/(-r) by field_simp; ring]
    field_simp
  · intro t ht
    rw [loss_step h hr ht,Fin.sum_univ_succ,b.drop t ht]
    simp only [Fin.cons_zero,Fin.cons_succ]
    congr 1
    have k : 0 < t-r := by linarith
    rw [show 1+t*(1/(-r)) = (t-r)/(-r) by field_simp; ring]
    field_simp

theorem Ordinary.breakdown (o : Ordinary p q) (h : Negative p) (d : q.degree < p.degree)
    (e : p.degree = ↑n) : ∃ l c : Fin n → ℝ, Breakdown p q l c := by
  induction n generalizing p q with
  | zero =>
    have y := natDegree_le_iff_degree_le.mpr e.le
    have z : q = 0 := degree_eq_bot.mp (by simpa [e] using d)
    rw [z,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero y)]
    exact ⟨0,0,by constructor <;> simp [rate,slope,score,loss]⟩
  | succ n ih =>
    obtain ⟨r,u,s,t,f⟩ := h.split (by rw [e]; exact_mod_cast Nat.succ_ne_zero n)
    rw [t] at o d e ⊢
    obtain ⟨a,v,ha,m,b⟩ := o.factor
    rw [m] at d ⊢
    have k : u.degree = ↑n := by
      rw [degree_mul,degree_X_sub_C,degree_eq_natDegree f.ne,add_comm] at e
      rw [degree_eq_natDegree f.ne]
      have y : u.natDegree + 1 = n+1 := by exact_mod_cast e
      rw [Nat.add_right_cancel y]
    obtain ⟨l,c,g⟩ := ih b f (deleted_degree f.ne d) k
    exact ⟨_,_,g.cons f s ha⟩

end Deletion

#print axioms Deletion.Breakdown.cons
#print axioms Deletion.Ordinary.breakdown
