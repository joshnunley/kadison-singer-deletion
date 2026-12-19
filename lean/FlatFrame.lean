import Selector
import Mathlib.Analysis.Fourier.ZMod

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

open AddChar ZMod
variable {k : ℕ} [NeZero k]

theorem char_product (a b j : ZMod k) :
    stdAddChar (a*j) * conj (stdAddChar (b*j)) = stdAddChar ((a-b)*j) := by
  rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,sub_mul,sub_eq_add_neg]

theorem char_sum (a b : ZMod k) :
    ∑ j : ZMod k, stdAddChar ((a-b)*j) = if a = b then (k:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar k (sub_ne_zero.mpr h))

def tones (r : ι → ℝ) (s : ι → ZMod k) (j : ZMod k) (i : ι) :=
  (Real.sqrt (r i):ℂ) * stdAddChar (s i*j)

omit [Fintype ι] [DecidableEq ι] in
theorem tone_entry (r : ι → ℝ) (s : ι → ZMod k) (j : ZMod k) (i l : ι) :
    outer (tones r s j) i l =
      ((Real.sqrt (r i) * Real.sqrt (r l) : ℝ):ℂ) * stdAddChar ((s i-s l)*j) := by
  simp only [outer,vecMulVec_apply,Pi.star_apply,tones,Complex.star_def,map_mul,
    Complex.conj_ofReal,Complex.ofReal_mul]
  rw [mul_mul_mul_comm,char_product]

omit [Fintype ι] in
theorem flat_means {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (s : ι → ZMod k)
    (inj : ∀ i l, r i ≠ 0 → r l ≠ 0 → s i = s l → i = l) :
    (uniform (ZMod k)).mean (fun j => outer (tones r s j)) = diagonal (asComplex r) := by
  ext i l
  simp only [Law.mean,uniform,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    ZMod.card,tone_entry,← mul_sum,char_sum,diagonal_apply,asComplex]
  by_cases e : i = l
  · subst l
    rw [if_pos rfl,if_pos rfl,← sq,Real.sq_sqrt (hr i)]
    push_cast
    have hk : (k:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
    field_simp
  rw [if_neg e]
  by_cases y : s i = s l
  · have f : r i = 0 ∨ r l = 0 := by
      by_contra! h
      exact e (inj i l h.1 h.2 y)
    rcases f with f|f <;> simp [f]
  simp [y]

omit [DecidableEq ι] in
theorem flat_lengths {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (s : ι → ZMod k) (j : ZMod k) :
    (outer (tones r s j)).trace.re = ∑ i, r i := by
  rw [trace,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [diag_apply,tone_entry,← sq,Real.sq_sqrt (hr i),sub_self,zero_mul,
    map_zero_eq_one,mul_one,Complex.ofReal_re]

omit [DecidableEq ι] in
theorem rotate_outer (V : Mat ι) (x : ι → ℂ) :
    outer (V *ᵥ x) = V * outer x * Vᴴ := by
  rw [outer,outer,mul_vecMulVec,vecMulVec_mul,star_mulVec]

/-- Mixing the nonzero eigenvectors gives k equal-length columns, zeros allowed. -/
theorem flat_frame (a : A.PosSemidef) (r : A.rank ≤ k) :
    ∃ v : ZMod k → ι → ℂ, (uniform (ZMod k)).mean (fun j => outer (v j)) = A ∧
      ∀ j, (outer (v j)).trace.re = A.trace.re := by
  let l := a.isHermitian.eigenvalues
  let U := a.isHermitian.eigenvectorUnitary
  have e : Fintype.card {i // l i ≠ 0} ≤ Fintype.card (ZMod k) := by
    rw [ZMod.card]
    rwa [a.isHermitian.rank_eq_card_non_zero_eigs] at r
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le e
  let s (i) : ZMod k := if g : l i ≠ 0 then f ⟨i,g⟩ else 0
  have inj (i j) (x : l i ≠ 0) (y : l j ≠ 0) (b : s i = s j) : i = j := by
    simp only [s,dif_pos x,dif_pos y] at b
    exact congrArg Subtype.val (f.injective b)
  have pos : ∀ i, 0 ≤ l i := a.eigenvalues_nonneg
  refine ⟨fun j => (U : Mat ι) *ᵥ tones l s j,?_,?_⟩
  · have b := flat_means pos s inj
    suffices z : (uniform (ZMod k)).mean
        (fun j => outer ((U : Mat ι) *ᵥ tones l s j)) =
        (U : Mat ι) * ((uniform (ZMod k)).mean (fun j => outer (tones l s j))) * (U : Mat ι)ᴴ by
      rw [z,b]
      exact a.isHermitian.spectral_theorem.symm
    simp only [Law.mean,rotate_outer,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  intro j
  rw [rotate_outer,trace_mul_cycle,show (U : Mat ι)ᴴ * (U : Mat ι) = 1 from
    Unitary.coe_star_mul_self U,one_mul,flat_lengths pos,a.isHermitian.trace_eq_sum_eigenvalues,
    Complex.re_sum]
  rfl

end Deletion

#print axioms Deletion.char_product
#print axioms Deletion.char_sum
#print axioms Deletion.tone_entry
#print axioms Deletion.flat_means
#print axioms Deletion.flat_lengths
#print axioms Deletion.rotate_outer
#print axioms Deletion.flat_frame
