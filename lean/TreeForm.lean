import BranchMix

noncomputable section
open scoped Classical
open Finset Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
namespace Deletion

variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ} {T : Fork D M V I L}

def bil (A : Mat V) (x y : V → ℝ) : ℂ := star (asComplex x) ⬝ᵥ (A *ᵥ asComplex y)

theorem bil_sum (A : I → Mat V) (x y : V → ℝ) :
    bil (∑ i, A i) x y = ∑ i, bil (A i) x y := by
  simp only [bil,Matrix.sum_mulVec,dotProduct_sum]

theorem bil_sub (A B : Mat V) (x y : V → ℝ) :
    bil (A-B) x y = bil A x y - bil B x y := by
  rw [bil,bil,bil,sub_mulVec,dotProduct_sub]

theorem bil_mean [Nonempty I] (A : I → Mat V) (x y : V → ℝ) :
    bil ((uniform I).mean A) x y = ((Fintype.card I:ℂ))⁻¹ * ∑ i, bil (A i) x y := by
  simp only [Law.mean,uniform,bil,Matrix.sum_mulVec,dotProduct_sum,Matrix.smul_mulVec,dotProduct_smul,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,mul_sum]

variable [DecidableEq V]

theorem bil_play (p : V) (c : M → V) (a b : ℝ) (w : Option M) (x y : V → ℝ) :
    bil (play p c a b w) x y =
      ↑((a*x p + b*proj w (fun j => x (c j))) * (a*y p + b*proj w (fun j => y (c j)))) := by
  have e (z t : V → ℝ) : star (asComplex z) ⬝ᵥ asComplex t = (↑(z ⬝ᵥ t):ℂ) := by
    simp [asComplex,dotProduct]
  rw [bil,play,outer,vecMulVec_mulVec,e,dotProduct_smul,e,dotProduct_comm x,
    atom_apply,atom_apply,Complex.ofReal_mul,op_smul_eq_mul]

theorem bil_centered [Nonempty M] (p : V) (c : M → V) (a b : ℝ) (w : Option M) (x y : V → ℝ) :
    bil (play p c a b w) x y - bil ((uniform _).mean (play p c a b)) x y =
      ↑(wave a b (x p) (y p) w (fun j => x (c j)) (fun j => y (c j))) := by
  simp only [bil_mean,bil_play,wave,dotProduct,Complex.ofReal_sub]
  congr 1
  rw [← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_mul,
    affine_cov]

theorem bil_pad (p : V) (c : M → V) (a : ℝ) (w : Option M) (x y : V → ℝ) :
    bil (play p c a 0 w) x y - bil ((uniform _).mean (play p c a 0)) x y = 0 := by
  simp only [bil_mean,bil_play,zero_mul,add_zero,sum_const,card_univ,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (Fintype.card (Option M):ℂ) ≠ 0),sub_self]

variable {N : Type} [Fintype N] [Nonempty N] [Nonempty M]

theorem bil_tree (T : Fork D M V I L) (a b : ℝ)
    (g : Fintype.card D * a^2 + b^2 / Fintype.card M ≤ 1)
    (w : I ⊕ (V × N) → Option M) (x y : V → ℝ) :
    bil (∑ i, padded N T a b i (w i)) x y =
      ↑(x ⬝ᵥ y) + ↑(song T a b (fun i => w (.inl i)) x y) := by
  rw [add_comm,← sub_eq_iff_eq_add]
  have eq : (↑(x ⬝ᵥ y):ℂ) = bil (∑ i, (uniform (Option M)).mean (padded N T a b i)) x y := by
    rw [exact_fill N T g,bil,one_mulVec]
    simp [dotProduct,asComplex]
  rw [eq,bil_sum,bil_sum,← sum_sub_distrib,Fintype.sum_sum_type]
  simp only [padded,treePlay,bil_pad,sum_const_zero,add_zero]
  simp only [bil_centered,song,Complex.ofReal_sum]


end Deletion

#print axioms Deletion.bil_sum
#print axioms Deletion.bil_sub
#print axioms Deletion.bil_mean
#print axioms Deletion.bil_play
#print axioms Deletion.bil_centered
#print axioms Deletion.bil_pad
#print axioms Deletion.bil_tree
