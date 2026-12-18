import Energy

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ}
variable [DecidableEq V] {p c : V} {T : Fork D M V I L}
variable [Nonempty M] {N : Type} [Fintype N] [Nonempty N] {ε : ℝ}

def pad (N : Type) [Fintype N] (T : Fork D M V I L) (a b : ℝ) (v : V) :=
  Real.sqrt ((1-totalLoad T a b v)/(Fintype.card N : ℝ))

def padded (N : Type) [Fintype N] (T : Fork D M V I L) (a b : ℝ) :
    I ⊕ (V × N) → Option M → Mat V
  | .inl i => treePlay T a b i
  | .inr (v,_) => play v (fun _ => v) (pad N T a b v) 0

omit [Nonempty M] in
theorem pad_sq (N : Type) [Fintype N] (T : Fork D M V I L)
    (g : Fintype.card D * a^2 + b^2 / Fintype.card M ≤ 1) (v : V) :
    pad N T a b v ^ 2 = (1-totalLoad T a b v)/(Fintype.card N:ℝ) :=
  Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ((total_bound T a b v).trans g)) (by positivity))

omit [Nonempty M] in
theorem pad_load (N : Type) [Fintype N] [Nonempty N] (T : Fork D M V I L)
    (g : Fintype.card D * a^2 + b^2 / Fintype.card M ≤ 1) (v : V) :
    ∑ u : V, ∑ _ : N, loadAt u (fun _ : M => u) (pad N T a b u) 0 v =
      1-totalLoad T a b v := by
  simp [loadAt,pad_sq N T g,hit,apply_ite]
  field_simp

theorem exact_fill (N : Type) [Fintype N] [Nonempty N] (T : Fork D M V I L)
    (g : Fintype.card D * a^2 + b^2 / Fintype.card M ≤ 1) :
    ∑ i, (uniform (Option M)).mean (padded N T a b i) = 1 := by
  ext v u
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,padded,treePlay,play_mean,
    Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply]
  by_cases k : v = u
  · subst u
    simp only [if_true,asComplex,← Complex.ofReal_sum,← Complex.ofReal_add,pad_load N T g]
    change ((totalLoad T a b v + (1-totalLoad T a b v) : ℝ):ℂ) = 1
    simp
  simp [k]

omit [Nonempty N] in
theorem fill_rank (i : I ⊕ (V × N)) :
    ((uniform (Option M)).mean (padded N T a b i)).rank ≤ Fintype.card M + 1 := by
  rcases i with i|⟨v,l⟩ <;> exact play_rank _ _ _ _

theorem fill_trace (g : Fintype.card D * a^2 + b^2 / Fintype.card M ≤ 1)
    (e : a^2+b^2 ≤ ε) (k : 1/(Fintype.card N:ℝ) ≤ ε) (i : I ⊕ (V × N)) :
    ((uniform (Option M)).mean (padded N T a b i)).trace.re ≤ ε := by
  rcases i with i|⟨v,l⟩
  · rw [padded,treePlay,play_trace]
    exact e
  rw [padded,play_trace,pad_sq N T g,zero_pow (by decide),add_zero]
  exact (div_le_div_of_nonneg_right (sub_le_self _ (total_nonneg T a b v)) (by positivity)).trans k

omit [Nonempty N] in
theorem fill_equal (i : I ⊕ (V × N)) (w : Option M) :
    (padded N T a b i w).trace.re = ((uniform (Option M)).mean (padded N T a b i)).trace.re := by
  rcases i with i|⟨v,l⟩
  · rw [padded,treePlay,play_trace,atom_square _ _ _ _ _ (T.distinct i) (T.apart i)]
  rw [padded,play_trace,pad_square]
  ring

end Deletion

#print axioms Deletion.pad_sq
#print axioms Deletion.pad_load
#print axioms Deletion.exact_fill
#print axioms Deletion.fill_rank
#print axioms Deletion.fill_trace
#print axioms Deletion.fill_equal
