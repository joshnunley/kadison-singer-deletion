import OrderDrop
import Tail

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

theorem det_shift (h : H.IsHermitian) (t x : ℝ) :
    (t • H+x • (1 : Mat ι)).det.re = ∏ i, (t*h.eigenvalues i+x) := by
  let U := h.eigenvectorUnitary
  let E := Unitary.conjStarAlgAut ℂ _ (star U)
  have inv (A : Mat ι) : (E A).det = A.det := by
    unfold E
    rw [Unitary.conjStarAlgAut_star_apply]
    rw [det_mul_comm,← mul_assoc,← Unitary.coe_star,Unitary.coe_mul_star_self,one_mul]
  rw [← inv,← Complex.coe_smul,← Complex.coe_smul x,map_add,map_smul,map_smul,map_one]
  have eq : E H = Matrix.diagonal (fun j => (h.eigenvalues j:ℂ)) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  rw [eq,← diagonal_smul,smul_one_eq_diagonal,diagonal_add,det_diagonal]
  simp only [Pi.smul_apply,smul_eq_mul,← Complex.ofReal_mul,← Complex.ofReal_add,
    ← Complex.ofReal_prod,Complex.ofReal_re]

theorem det_floor {d : ℕ} (h : H.PosSemidef) (ht : 0 < t)
    (r : Fintype.card ι ≤ H.rank + d) :
    FloorAt (fun x => (t • H+x • (1 : Mat ι)).det.re) d := by
  let lam := h.isHermitian.eigenvalues
  let S := univ.filter (fun i => lam i ≠ 0)
  have y (i) (e : i ∈ S) : 0 < t * lam i :=
    mul_pos ht ((h.eigenvalues_nonneg i).lt_of_ne (Ne.symm (mem_filter.mp e).2))
  have rs : H.rank = S.card := by
    rw [h.isHermitian.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  have rc : (Sᶜ).card ≤ d := by rw [card_compl]; omega
  refine ⟨∏ i ∈ S, (t * lam i),prod_pos y,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx h1
  change 0 < x at hx
  rw [det_shift h.isHermitian,← prod_mul_prod_compl S]
  have eq : (∏ i ∈ Sᶜ, (t*lam i+x)) = x^((Sᶜ).card) := by
    rw [← prod_const]
    refine prod_congr rfl fun i e => ?_
    have v : lam i = 0 := by simpa [S] using e
    rw [v,mul_zero,zero_add]
  change _ ≤ (∏ i ∈ S, (t*lam i+x)) * ∏ i ∈ Sᶜ, (t*lam i+x)
  rw [eq]
  have u := prod_le_prod (fun i a => (y i a).le)
    (fun i _ => le_add_of_nonneg_right (a:=t*lam i) hx.le)
  exact mul_le_mul u (pow_le_pow_of_le_one hx.le (le_of_lt h1) rc) (by positivity)
    ((prod_pos y).le.trans u)

end Deletion

#print axioms Deletion.det_shift
#print axioms Deletion.det_floor
