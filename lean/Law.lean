import Move

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}
variable {J : Type} [Fintype J]

/-- Index by the support, so each index is a possible outcome. -/
structure Law (J : Type) [Fintype J] where
  w : J → ℝ
  pos : ∀ j, 0 < w j
  total : ∑ j, w j = 1

theorem Law.ne (p : Law J) : Nonempty J := by
  by_contra! t
  have := p.total
  simp at this

def Law.mean (p : Law J) (u : J → Mat ι) : Mat ι := ∑ j, p.w j • u j

omit [Fintype ι] [DecidableEq ι] in
theorem Law.semidefinite (p : Law J) {u : J → Mat ι} (e : ∀ j, (u j).PosSemidef) :
    (p.mean u).PosSemidef := by
  exact posSemidef_sum univ fun j _ => (e j).smul (p.pos _).le

omit [Fintype ι] [DecidableEq ι] [Fintype J] in
theorem Slots.parts (s : Slots n f) (H : Mat ι) (u : J → Mat ι) (w : J → ℝ) (S : Finset J) :
    read (partialAt (∑ j ∈ S, w j • u j) f) H =
      ∑ j ∈ S, (w j:ℂ) * read (partialAt (u j) f) H := by
  simp only [read,partialAt]
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty,show vec (0 : Mat ι) = 0 from rfl,s.dir_zero]
  | @insert j S m ih =>
    rw [sum_insert m,sum_insert m,show vec (w j • u j + ∑ k ∈ S, w k • u k) =
        (w j:ℂ) • vec (u j) + vec (∑ k ∈ S, w k • u k) by simp [vec,Complex.coe_smul],
      s.dir_plus,s.dir_smul,ih]

omit [Fintype ι] [DecidableEq ι] in
theorem Slots.affine (s : Slots n f) (H : Mat ι) (u : J → Mat ι) (p : Law J) :
    (read (Deletion.advance (p.mean u) f) H).re =
    ∑ j, p.w j * (read (Deletion.advance (u j) f) H).re := by
  simp only [read_step,Complex.sub_re,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul,
    Law.mean,s.parts,Complex.re_sum,Complex.re_ofReal_mul]

theorem Stage.draw (s : Stage n f) (m : H.IsHermitian) (p : Law J)
    {u : J → Mat ι} (e : ∀ j, (u j).PosSemidef) (h : Above (advance (p.mean u) f) H) :
    ∃ j, Above (advance (u j) f) H := by
  have q := h.1
  rw [s.slots.affine] at q
  by_contra! z
  refine q.not_ge (sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (p.pos j).le ?_)
  exact le_of_not_gt fun t => z j (s.replace m (p.semidefinite e) h (e _) t)

theorem Stage.pass (s : Stage n f) (u : PositiveList L) (A : Mat ι) :
    addList L (advance A f) = advance A (addList L f) := by
  induction L with
  | nil => rfl
  | cons B L ih =>
    have r : PositiveList L := fun C m => u _ (List.mem_cons_of_mem _ m)
    rw [add_cons,ih r,add_cons,(s.run r).slots.swap]

end Deletion

#print axioms Deletion.Law.ne
#print axioms Deletion.Law.semidefinite
#print axioms Deletion.Slots.parts
#print axioms Deletion.Slots.affine
#print axioms Deletion.Stage.draw
#print axioms Deletion.Stage.pass
