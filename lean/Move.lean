import Singular

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}

theorem Stage.threshold (s : Stage n f) (m : H.IsHermitian) (h : Above f H) (B : Mat ι) :
    0 < (read (advance B f) H).re ↔ barrier f H B < 1 := by
  rw [read_step,Complex.sub_re,sub_pos,barrier]
  conv_rhs => rw [← s.mirrors.real m,Complex.div_ofReal_re,div_lt_one h.1]

theorem Stage.undo_at (s : Stage n f) (m : H.IsHermitian) (a : A.PosSemidef)
    (h : Above (advance A f) H) : 0 < (read f H).re := by
  have y := (s.next a).negative_psd m h a
  have e : sectionPoly (advance A f) H A = sectionPoly f H A - derivative (sectionPoly f H A) := by
    apply Polynomial.funext
    intro z
    rw [(s.next a).slots.section_eval,read_step,eval_sub,s.slots.section_eval,s.slots.section_diff]
  have u : 0 < ((sectionPoly (advance A f) H A).eval 0).re := by
    rw [(s.next a).slots.constant]
    exact h.1
  rw [e] at y u
  rw [← s.slots.constant H A]
  exact undo_derivative y u

theorem Stage.undo (s : Stage n f) (m : H.IsHermitian) (a : A.PosSemidef)
    (h : Above (advance A f) H) : Above f H :=
  ⟨s.undo_at m a h,fun _ k => s.undo_at (m.add k.isHermitian) a (h.raise k)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Slots.ray_score (h : Slots (n+1) f) (H A B : Mat ι) (t : ℝ) :
    score (sectionPoly f H A) (sectionPoly (partialAt B f) H A) t =
      barrier f (H+t • A) B := by
  rw [score,h.section_eval,(h.partial B).section_eval,Complex.coe_smul,barrier]

omit [Fintype ι] [DecidableEq ι] in
theorem Slots.ray_rate (h : Slots n f) (H A : Mat ι) (t : ℝ) :
    rate (sectionPoly f H A) t = barrier f (H+t • A) A := by
  rw [rate,slope,h.section_diff,h.section_eval,Complex.coe_smul,barrier]

theorem Stage.down (s : Stage n f) (m : H.IsHermitian) (h : Above f H)
    (a : A.PosSemidef) (b : B.PosSemidef) :
    barrier f (H+A) B ≤ barrier f H B := by
  obtain ⟨l,c,u⟩ := s.breakdown m h a b
  have r := u.value 1 zero_le_one
  have y := u.totals.2
  rw [s.slots.ray_score,one_smul] at r
  rw [s.slots.ray_score,zero_smul,add_zero] at y
  rw [r,y]
  exact sum_le_sum fun i _ => div_le_self (u.weights i)
    (le_add_of_nonneg_right (mul_nonneg zero_le_one (u.pos i)))

theorem Stage.retain (s : Stage n f) (m : H.IsHermitian) (h : Above f H)
    (b : B.PosSemidef) (e : barrier f H B < 1) : Above (advance B f) H := by
  refine ⟨(s.threshold m h B).mpr e,fun K a => ?_⟩
  exact (s.threshold (m.add a.isHermitian) (h.raise a) B).mpr
    ((s.down m h a.posSemidef b).trans_lt e)

theorem Stage.replace (s : Stage n f) (m : H.IsHermitian)
    (a : A.PosSemidef) (h : Above (advance A f) H)
    (b : B.PosSemidef) (score : 0 < (read (advance B f) H).re) : Above (advance B f) H :=
  s.retain m (s.undo m a h) b ((s.threshold m (s.undo m a h) B).mp score)

def addList (L : List (Mat ι)) (f : Mat ι × ℂ → ℂ) := L.foldr advance f

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem add_nil (f : Mat ι × ℂ → ℂ) : addList [] f = f := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem add_cons (A : Mat ι) (L : List (Mat ι)) (f : Mat ι × ℂ → ℂ) :
    addList (A::L) f = advance A (addList L f) := rfl

def PositiveList (L : List (Mat ι)) := ∀ A ∈ L, A.PosSemidef

omit [Fintype ι] [DecidableEq ι] in
theorem PositiveList.sum (d : PositiveList L) : L.sum.PosSemidef := by
  induction L with
  | nil => exact .zero
  | cons A L ih =>
    rw [List.sum_cons]
    exact (d A (List.mem_cons_self ..)).add (ih fun B l => d B (List.mem_cons_of_mem _ l))

theorem Stage.run (s : Stage n f) (h : PositiveList L) : Stage n (addList L f) := by
  induction L with
  | nil => exact s
  | cons A L ih =>
    exact (ih (fun B t => h B (List.mem_cons_of_mem _ t))).next (h A (List.mem_cons_self ..))

omit [Fintype ι] [DecidableEq ι] in
theorem psd_map {I : Type} {A : I → Mat ι} (d : ∀ i, (A i).PosSemidef) (l : List I) :
    PositiveList (l.map A) := by
  intro B t
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
  exact d i

end Deletion

#print axioms Deletion.Stage.threshold
#print axioms Deletion.Stage.undo_at
#print axioms Deletion.Stage.undo
#print axioms Deletion.Slots.ray_score
#print axioms Deletion.Slots.ray_rate
#print axioms Deletion.Stage.down
#print axioms Deletion.Stage.retain
#print axioms Deletion.Stage.replace
#print axioms Deletion.add_nil
#print axioms Deletion.add_cons
#print axioms Deletion.PositiveList.sum
#print axioms Deletion.Stage.run
#print axioms Deletion.psd_map
