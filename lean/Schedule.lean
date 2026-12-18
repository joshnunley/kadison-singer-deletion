import Budget
import Closure

noncomputable section
open scoped Classical
open Finset
namespace Deletion

open Polynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B H K : Matrix ι ι ℂ} {z : ℂ}
    {x : ι → ℂ} {t : ℝ}
variable {f g : Mat ι × ℂ → ℂ} {n : ℕ} {L : List (Mat ι)}
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {p : ∀ i, Law (J i)} {u : ∀ i, J i → Mat ι}

def Available (f : Mat ι × ℂ → ℂ) (H A : Mat ι) (t : ℝ) :=
  ∃ k : ℕ, Step k t ∧ Ready f H A k t

theorem Stage.propagate {A : I → Mat ι} {τ : I → ℝ}
    (s : Stage n f) (m : H.IsHermitian) (h : Above f H)
    (e : ∀ i, Available f H (A i) (τ i)) (l : List I) :
    Above (addList (l.map A) f) (H+(l.map fun i => τ i • A i).sum) ∧
    ∀ i, Available (addList (l.map A) f) (H+(l.map fun i => τ i • A i).sum) (A i) (τ i) := by
  have d (i) := (e i).choose_spec.2.psd
  have ht (i) := (e i).choose_spec.1.pos
  induction l with
  | nil => simpa only [List.map_nil,List.sum_nil,add_zero,add_nil] using And.intro h e
  | cons i l ih =>
    obtain ⟨p,r⟩ := ih
    have y := s.run (psd_map d l)
    have j := m.add (psd_map (A:=fun i => τ i • A i)
      (fun i => (d i).smul (ht i).le) l).sum.isHermitian
    obtain ⟨k,g,u⟩ := r i
    rw [List.map_cons,List.map_cons,List.sum_cons,add_comm (τ i • A i),← add_assoc,add_cons]
    refine ⟨u.move g y j p,fun l => ?_⟩
    obtain ⟨a,b,v⟩ := r l
    exact ⟨a,b,u.pass v g b y j p⟩

variable [Fintype I] [Nonempty ι]

theorem schedule {τ : I → ℝ} (m : H.PosDef) (e : ∀ i j, (u i j).PosSemidef)
    (b : ∀ i, Available deltaForm H (means p u i) (τ i)) :
    ∃ w : ∀ i, J i, ∑ i, takeAt u w i ≤ H + ∑ i, τ i • means p u i := by
  obtain ⟨n,d⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=ι))
  have s := start d
  let l : List I := univ.toList
  have r (i) := (b i).choose_spec.2.psd
  have ht (i) := (b i).choose_spec.1.pos
  have k := (s.propagate m.isHermitian (det_above m) b l).1
  have v := m.add_posSemidef (psd_map (A:=fun i => τ i • means p u i)
    (fun i => (r i).smul (ht i).le) l).sum
  obtain ⟨w,f⟩ := s.select v.isHermitian e l (nodup_toList _) k
  have z := read_bound d (psd_take e l w) v.isHermitian f
  simp only [l,sum_map_toList] at z
  exact ⟨w,z⟩

end Deletion

#print axioms Deletion.Stage.propagate
#print axioms Deletion.schedule
