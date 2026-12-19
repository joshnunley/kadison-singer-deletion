import BoundaryStep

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

variable {m : ℕ} {R : Mat ι} {L : List I} {U : I → Mat ι}
  {d : ℕ}

/-- The matrix at which to evaluate the polynomial for a list of processed means. -/
def plateau (m : ℕ) (R : Mat ι) (U : I → Mat ι) (L : List I) :=
  ((m+1:ℕ):ℝ) • (R + (L.map U).sum)

omit [Fintype ι] [DecidableEq ι] in
theorem plateau_cons (i : I) : plateau m R U (i::L) =
    plateau m R U L + ((m+1:ℕ):ℝ) • U i := by
  rw [plateau,plateau,List.map_cons,List.sum_cons,add_comm (U i),← add_assoc,smul_add]

omit [Fintype ι] [DecidableEq ι] in
theorem plateau_base (i : I) : plateau m R U (i::L) =
    plateau m (R + U i) U L := by
  rw [plateau,plateau,List.map_cons,List.sum_cons,add_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem plateau_sum (K : Mat ι) :
    plateau m R U L + K = ((m+1:ℕ):ℝ) • R + K +
      (L.map fun i => ((m+1:ℕ):ℝ) • U i).sum := by
  rw [plateau,smul_add,add_right_comm]
  congr 1
  induction L with
  | nil => simp
  | cons i L ih => rw [List.map_cons,List.sum_cons,smul_add,ih,List.map_cons,List.sum_cons]

variable (hm : 0 < m) (a : ∀ i, (U i).PosSemidef) (r : ∀ i, (U i).rank ≤ m+1)

include hm a r in
theorem plateau_available (p : H.PosDef) (i : I) :
    Available deltaForm H (U i) ((m+1:ℕ):ℝ) := by
  refine ⟨m,⟨hm,by positivity,by simp⟩,a i,?_,start_tail p (a i) (r i)⟩
  simp [Fee]
  positivity

include hm a r in
theorem plateau_above (d : Fintype.card ι = n+1) (v : R.PosSemidef) (k : K.PosDef)
    (L : List I) :
    Above (addList (L.map U) deltaForm) (plateau m R U L + K) := by
  have p : (((m+1:ℕ):ℝ) • R + K).PosDef := by
    rw [add_comm]
    exact k.add_posSemidef (v.smul (by positivity))
  rw [plateau_sum]
  exact ((start d).propagate p.isHermitian (det_above p) (plateau_available hm a r p) L).1

include hm a r in
theorem plateau_tail (d : Fintype.card ι = n+1) (v : R.PosSemidef) (k : K.PosDef)
    (L : List I) (i : I) :
    Tail (addList (L.map U) deltaForm) (plateau m R U L + K) (U i) (m+1) := by
  have p : (((m+1:ℕ):ℝ) • R + K).PosDef := by
    rw [add_comm]
    exact k.add_posSemidef (v.smul (by positivity))
  intro t ht
  have q := p.add_posSemidef ((a i).smul ht.le)
  have b := (start d).passive q.isHermitian (det_above q) (a i)
    (plateau_available hm a r q) L
  rw [plateau_sum,add_right_comm]
  exact (mul_le_mul_of_nonneg_left b ht.le).trans (start_tail p (a i) (r i) t ht)

end Deletion

#print axioms Deletion.plateau_cons
#print axioms Deletion.plateau_base
#print axioms Deletion.plateau_sum
#print axioms Deletion.plateau_available
#print axioms Deletion.plateau_above
#print axioms Deletion.plateau_tail
