import Plateau
import FloorDet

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
variable {m d : ℕ} {R : Mat ι} {L : List I} {U : I → Mat ι}

/-- Every subfamily, including the empty family, passes the dimension test
with at most d dimensions missing. -/
def RankFits (m d : ℕ) (R : Mat ι) (U : I → Mat ι) (L : List I) :=
  ∀ S : List I, S.Sublist L → Fintype.card ι + m*S.length ≤
    (R + (S.map U).sum).rank + d + m*L.length

omit [DecidableEq ι] in
theorem RankFits.drop {i : I} (z : RankFits m d R U (i::L)) : RankFits m (d+m) R U L := by
  intro S h
  have q := z S (h.cons i)
  rw [List.length_cons,Nat.mul_succ] at q
  omega

omit [DecidableEq ι] in
theorem RankFits.keep {i : I} (z : RankFits m d R U (i::L)) : RankFits m d (R + U i) U L := by
  intro S h
  have q := z (i::S) (h.cons_cons i)
  rw [List.map_cons,List.sum_cons,← add_assoc,List.length_cons,List.length_cons,
    Nat.mul_succ,Nat.mul_succ] at q
  omega

def height (f : Mat ι × ℂ → ℂ) (H : Mat ι) (x : ℝ) :=
  (read f (H + x • (1 : Mat ι))).re

theorem Stage.height_eq (s : Stage n f) (H : Mat ι) :
    height f H = realSection (sectionPoly f H 1) := by
  funext x
  rw [height,realSection,s.slots.section_eval,Complex.coe_smul]

set_option maxHeartbeats 600000 in
/-- The order at the boundary is bounded by the worst dimension deficit.
The proof uses only the scalar section of the insertion tensor. -/
theorem deficiency_bound (hm : 0 < m) (a : ∀ i, (U i).PosSemidef)
    (r : ∀ i, (U i).rank ≤ m+1) (e : Fintype.card ι = n+1)
    (v : R.PosSemidef) (z : RankFits m d R U L) :
    FloorAt (height (addList (L.map U) deltaForm) (plateau m R U L)) d := by
  induction L generalizing R d with
  | nil =>
    have b := z [] (List.Sublist.refl _)
    simp only [List.length_nil,mul_zero,add_zero,List.map_nil,List.sum_nil] at b
    rw [List.map_nil,add_nil,plateau,List.map_nil,List.sum_nil,add_zero]
    exact det_floor v (by positivity) b
  | cons i L ih =>
    have F := ih v z.drop
    have G := ih (v.add (a i)) z.keep
    rw [← plateau_base] at G
    have s := (start e).run (psd_map a (i::L))
    rw [s.height_eq]
    apply floor_combine F G
    · rw [← s.height_eq]
      filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < x at hx
      exact (plateau_above hm a r e v (PosDef.one.smul hx) (i::L)).1
    rw [← s.height_eq]
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    have h := plateau_above hm a r e v (PosDef.one.smul hx) L
    have t := plateau_tail hm a r e v (PosDef.one.smul hx) L i
    have p : (plateau m R U L + x • (1 : Mat ι)).IsHermitian :=
      (((v.add (psd_map a L).sum).smul (by positivity : 0 ≤ ((m+1:ℕ):ℝ))).add
        (PosSemidef.one.smul hx.le)).isHermitian
    simp only [height,plateau_cons,List.map_cons,add_cons]
    rw [add_right_comm (plateau m R U L) _ (x • (1 : Mat ι))]
    exact ((start e).run (psd_map a L)).boundary_step p h (a i) t

end Deletion

#print axioms Deletion.RankFits.drop
#print axioms Deletion.RankFits.keep
#print axioms Deletion.Stage.height_eq
#print axioms Deletion.deficiency_bound
