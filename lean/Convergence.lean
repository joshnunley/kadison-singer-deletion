import Breakdown

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}
variable {n : ℕ} {l c : Fin n → ℝ}
variable {P Q : ℕ → ℂ[X]} {L W : ℕ → Fin n → ℝ}

/-- Convergence of the section and its first derivative at fixed arguments. -/
structure Converges (P : ℕ → ℂ[X]) (p : ℂ[X]) : Prop where
  val : ∀ z : ℂ, Tendsto (fun i => (P i).eval z) atTop (𝓝 (p.eval z))
  diff : ∀ z : ℂ, Tendsto (fun i => (derivative (P i)).eval z) atTop (𝓝 ((derivative p).eval z))

theorem Converges.subseq (h : Converges P p) {φ : ℕ → ℕ} (m : StrictMono φ) :
    Converges (P ∘ φ) p :=
  ⟨fun z => (h.val z).comp m.tendsto_atTop,fun z => (h.diff z).comp m.tendsto_atTop⟩

theorem Converges.rate_lim (h : Converges P p) (k : p.eval (t:ℂ) ≠ 0) :
    Tendsto (fun i => rate (P i) t) atTop (𝓝 (rate p t)) :=
  (Complex.continuous_re.tendsto _).comp ((h.diff _).div (h.val _) k)

theorem Converges.score_lim (h : Converges P p) (g : Converges Q q) (k : p.eval (t:ℂ) ≠ 0) :
    Tendsto (fun i => score (P i) (Q i) t) atTop (𝓝 (score p q t)) :=
  (Complex.continuous_re.tendsto _).comp ((g.val _).div (h.val _) k)

theorem Converges.loss_lim (h : Converges P p) (g : Converges Q q) (k : p.eval (t:ℂ) ≠ 0) :
    Tendsto (fun i => loss (P i) (Q i) t) atTop (𝓝 (loss p q t)) :=
  (Complex.continuous_re.tendsto _).comp
    ((((g.val _).div (h.val _) k).mul ((h.diff _).div (h.val _) k)).sub
      ((g.diff _).div (h.val _) k))

theorem factored_negative (e : p.eval 0 ≠ 0) (k : ∀ i, 0 ≤ l i)
    (f : ∀ z : ℂ, p.eval z = p.eval 0 * ∏ i, (1+z*(l i:ℂ))) : Negative p := by
  intro z h
  rw [f,mul_eq_zero,or_iff_right e,Finset.prod_eq_zero_iff] at h
  obtain ⟨i,_,m⟩ := h
  have s : 0 < l i := (k i).lt_of_ne (fun a => by simp [← a] at m)
  have d : (l i:ℂ) ≠ 0 := by exact_mod_cast s.ne'
  refine ⟨-(1/l i),neg_neg_of_pos (one_div_pos.mpr s),?_⟩
  push_cast
  rw [← neg_div,eq_div_iff d]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact m)

theorem lim_equal {A : Type} [TopologicalSpace A] [T2Space A] {f g : ℕ → A} {x y : A}
    (a : Tendsto f atTop (𝓝 x)) (b : Tendsto g atTop (𝓝 y)) (e : ∀ i, f i = g i) : x=y :=
  tendsto_nhds_unique (a.congr e) b

end Deletion

#print axioms Deletion.Converges.subseq
#print axioms Deletion.Converges.rate_lim
#print axioms Deletion.Converges.score_lim
#print axioms Deletion.Converges.loss_lim
#print axioms Deletion.factored_negative
#print axioms Deletion.lim_equal
