import Convergence

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Filter Topology
open scoped ComplexConjugate
variable {p q u v : ℂ[X]} {a z : ℂ} {r t : ℝ}
variable {n : ℕ} {l c : Fin n → ℝ}
variable {P Q : ℕ → ℂ[X]} {L W : ℕ → Fin n → ℝ}

theorem breakdown_limit (h : Converges P p) (g : Converges Q q) (e : p.eval 0 ≠ 0)
    (b : ∀ i, Breakdown (P i) (Q i) (L i) (W i))
    (x : Tendsto L atTop (𝓝 l)) (y : Tendsto W atTop (𝓝 c)) : Breakdown p q l c := by
  have u := tendsto_pi_nhds.mp x
  have v := tendsto_pi_nhds.mp y
  have a (i) : 0 ≤ l i :=
    ge_of_tendsto (u i) (Eventually.of_forall fun j => (b j).pos i)
  have w (i) : 0 ≤ c i :=
    ge_of_tendsto (v i) (Eventually.of_forall fun j => (b j).weights i)
  have k (z : ℂ) : p.eval z = p.eval 0 * ∏ i, (1+z*(l i:ℂ)) := by
    refine lim_equal (h.val _) ((h.val _).mul (tendsto_finsetProd univ (fun i _ => ?_)))
      (fun j => (b j).shape z)
    exact tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp (u i)).const_mul z)
  have d := factored_negative e a k
  have den (t : ℝ) (i) : Tendsto (fun j => 1+t*L j i) atTop (𝓝 (1+t*l i)) :=
    tendsto_const_nhds.add ((u i).const_mul t)
  have nz (t : ℝ) (ht : 0 ≤ t) (i) : 1+t*l i ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (a i)))
  refine ⟨a,w,k,fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · exact lim_equal (h.rate_lim (d.away ht))
      (tendsto_finsetSum _ fun i _ => (u i).div (den t i) (nz t ht i))
      (fun j => (b j).slope t ht)
  · exact lim_equal (h.score_lim g (d.away ht))
      (tendsto_finsetSum _ fun i _ => (v i).div (den t i) (nz t ht i))
      (fun j => (b j).value t ht)
  · exact lim_equal (h.loss_lim g (d.away ht))
      (tendsto_finsetSum _ fun i _ =>
        ((v i).mul (u i)).div ((den t i).pow 2) (pow_ne_zero _ (nz t ht i)))
      (fun j => (b j).drop t ht)

theorem Breakdown.totals (b : Breakdown p q l c) :
    rate p 0 = ∑ i, l i ∧ score p q 0 = ∑ i, c i := by
  simpa using And.intro (b.slope 0 le_rfl) (b.value 0 le_rfl)

theorem compact_factors (h : Converges P p) (g : Converges Q q) (e : p.eval 0 ≠ 0)
    (b : ∀ i, ∃ l c : Fin n → ℝ, Breakdown (P i) (Q i) l c) :
    ∃ l c : Fin n → ℝ, Breakdown p q l c := by
  choose L W f using b
  have e' : p.eval ((0:ℝ):ℂ) ≠ 0 := by simpa
  obtain ⟨a,ha⟩ := (h.rate_lim e').bddAbove_range
  obtain ⟨d,hd⟩ := (h.score_lim g e').bddAbove_range
  let s := Set.Icc (0 : Fin n → ℝ) (fun _ => a)
  let t := Set.Icc (0 : Fin n → ℝ) (fun _ => d)
  have m (i) : (L i,W i) ∈ s ×ˢ t := by
    refine ⟨⟨(f i).pos,fun j => ?_⟩,⟨(f i).weights,fun j => ?_⟩⟩
    · have u := ha (Set.mem_range_self i)
      rw [(f i).totals.1] at u
      exact (single_le_sum (f:=L i) (fun k _ => (f i).pos k) (mem_univ j)).trans u
    have u := hd (Set.mem_range_self i)
    rw [(f i).totals.2] at u
    exact (single_le_sum (f:=W i) (fun k _ => (f i).weights k) (mem_univ j)).trans u
  have r : IsCompact (s ×ˢ t) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨l,c⟩,_,φ,k,u⟩ := r.tendsto_subseq (x:=fun i => (L i,W i)) m
  exact ⟨l,c,breakdown_limit (h.subseq k) (g.subseq k) e (L:=L ∘ φ) (W:=W ∘ φ)
    (fun i => f (φ i)) u.fst_nhds u.snd_nhds⟩

end Deletion

#print axioms Deletion.breakdown_limit
#print axioms Deletion.Breakdown.totals
#print axioms Deletion.compact_factors
