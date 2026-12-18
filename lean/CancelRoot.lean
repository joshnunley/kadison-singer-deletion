import Vertical

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}

theorem Ordinary.reduce (h : Ordinary ((X-C (r:ℂ))*p) (C a*p + (X-C (r:ℂ))*q))
    (nz : p.eval (r:ℂ) = 0 → a = 0) : Ordinary p q := by
  intro s b u v e f
  by_cases rs : r = s
  · subst s
    have t := nz (by simp [e])
    apply h r ((X-C (r:ℂ))*b)
    · rw [e,mul_assoc]
    simp [t,f,mul_assoc]
  obtain ⟨c,hc,k⟩ := h s b ((X-C (r:ℂ))*u) (C a*((X-C (s:ℂ))*u)+(X-C (r:ℂ))*v)
    (by rw [e]; ring) (by rw [e,f]; ring)
  simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,mul_zero,zero_add] at k
  refine ⟨c,hc,?_⟩
  apply mul_left_cancel₀ (show (s:ℂ)-r ≠ 0 by exact sub_ne_zero.mpr (by exact_mod_cast (Ne.symm rs)))
  rw [k,mul_left_comm]

theorem Ordinary.factor (h : Ordinary ((X-C (r:ℂ))*p) q) :
    ∃ (c : ℂ) (u : ℂ[X]), 0 ≤ c.re ∧ q = C c * p + (X-C (r:ℂ))*u ∧ Ordinary p u := by
  obtain ⟨b,nb,e⟩ := h r 1 p q (one_mul _).symm (one_mul _).symm
  let c : ℂ := if p.eval (r:ℂ) = 0 then 0 else b
  have n : 0 ≤ c.re := by unfold c; split; simp; exact nb
  have l : X-C (r:ℂ) ∣ q-C c*p := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_mul,eval_C,e]
    by_cases m : p.eval (r:ℂ) = 0 <;> simp [m,c]
  obtain ⟨u,t⟩ := l
  have g := sub_eq_iff_eq_add'.mp t
  refine ⟨c,u,n,g,?_⟩
  rw [g] at h
  exact h.reduce (fun m => if_pos m)

theorem deleted_degree (hp : p ≠ 0)
    (d : (C a*p + (X-C (r:ℂ))*q).degree < ((X-C (r:ℂ))*p).degree) :
    q.degree < p.degree := by
  have e : p.degree < ((X-C (r:ℂ))*p).degree := by
    rw [degree_mul,degree_X_sub_C]
    simpa using WithBot.add_lt_add_right (degree_ne_bot.mpr hp)
      (show (0 : WithBot ℕ) < 1 by decide)
  have m : (C a*p).degree ≤ p.degree := by
    simpa using (degree_mul_le (C a) p).trans
      (add_le_add_left (degree_C_le (a:=a)) _)
  have t := (degree_sub_le (C a*p+(X-C (r:ℂ))*q) (C a*p)).trans_lt
    (max_lt d (m.trans_lt e))
  rw [add_sub_cancel_left,degree_mul,degree_mul,degree_X_sub_C] at t
  exact (WithBot.add_lt_add_iff_left (by simp : (1 : WithBot ℕ) ≠ ⊥)).mp t

end Deletion

#print axioms Deletion.Ordinary.reduce
#print axioms Deletion.Ordinary.factor
#print axioms Deletion.deleted_degree
