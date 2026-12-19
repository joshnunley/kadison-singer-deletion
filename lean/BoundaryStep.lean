import PriceProduct
import OrderDrop
import Saving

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
variable {m d : ℕ}

/-- At the plateau step the mixed polynomial dominates a geometric mean
up to a constant. For orders of vanishing this constant drops out. -/
theorem Stage.boundary_step (s : Stage n f) (v : H.IsHermitian) (h : Above f H)
    (a : A.PosSemidef) (r : Tail f H A (m+1)) :
    (read f H).re * (read f (H+((m+1:ℕ):ℝ) • A)).re ^ m ≤
      ((m+1:ℕ):ℝ)^(m+1) * (read (advance A f) (H+((m+1:ℕ):ℝ) • A)).re ^ (m+1) := by
  let k := ((m+1:ℕ):ℝ)
  let W := H + k • A
  have kp : 0 < k := by unfold k; positivity
  have w : 0 < (read f W).re := (s.lift v h (a.smul kp.le)).1
  have herm : W.IsHermitian := v.add (a.smul kp.le).isHermitian
  obtain ⟨l,c,b⟩ := s.breakdown v h a a
  have price := b.price (tail_count s b r)
  rw [s.slots.ray_rate] at price
  have e := b.shape (k:ℂ)
  have q : (∏ i, (1 + (k:ℂ) * (l i:ℂ))) = ↑(∏ i, (1 + k*l i)) := by simp
  rw [s.slots.section_eval,Complex.coe_smul,s.slots.constant,q] at e
  have eq : (read f W).re = (read f H).re * ∏ i, (1 + k*l i) := by
    rw [show read f W = _ from e,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.ofReal_re]
  have eq' : (read (advance A f) W).re = (1-barrier f W A)*(read f W).re := by
    rw [read_step,Complex.sub_re,barrier,← s.mirrors.real herm,Complex.div_ofReal_re,
      Complex.ofReal_re,sub_mul,one_mul,div_mul_cancel₀ _ w.ne']
  have p : 0 < ∏ i, (1+k*l i) :=
    prod_pos fun i _ => add_pos_of_pos_of_nonneg one_pos (mul_nonneg kp.le (b.pos i))
  calc
    _ = (∏ i, (1+k*l i))⁻¹ * (read f W).re ^ (m+1) := by
      rw [pow_succ',← mul_assoc,eq,inv_mul_eq_div,mul_div_cancel_right₀ _ p.ne']
    _ ≤ (k*(1-barrier f W A))^(m+1) * (read f W).re ^ (m+1) :=
      mul_le_mul_of_nonneg_right price (pow_nonneg w.le _)
    _ = k^(m+1) * (read (advance A f) W).re ^ (m+1) := by
      rw [eq',mul_pow,mul_pow,mul_assoc]

theorem floor_combine {F G : ℝ → ℝ} {p : ℂ[X]}
    (a : FloorAt F (d+m)) (b : FloorAt G d)
    (h : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < realSection p x)
    (q : ∀ᶠ x : ℝ in 𝓝[>] 0, F x * G x ^ m ≤
      ((m+1:ℕ):ℝ)^(m+1) * (realSection p x)^(m+1)) :
    FloorAt (realSection p) d := by
  obtain ⟨u,hu,r⟩ := a
  obtain ⟨v,hv,s⟩ := b
  refine floor_power (m:=m) (c:=u*v^m/((m+1:ℕ):ℝ)^(m+1)) (by positivity) h ?_
  filter_upwards [r,s,q,self_mem_nhdsWithin] with x y z e hx
  change 0 < x at hx
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (((m+1:ℕ):ℝ)^_)]
  refine le_trans ?_ e
  rw [show d*(m+1)+m = d+m+d*m by ring,pow_add, pow_mul,mul_mul_mul_comm,← mul_pow]
  exact mul_le_mul y (pow_le_pow_left₀ (by positivity) z _) (by positivity)
    ((by positivity : 0 ≤ u*x^(d+m)).trans y)

end Deletion

#print axioms Deletion.Stage.boundary_step
#print axioms Deletion.floor_combine
