import Fork

noncomputable section
open scoped Classical
open Finset
namespace Deletion

variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ}
variable (T : Fork D M V I L)

abbrev Nodes (D M V : Type) := Unit ⊕ (D × M × V)
abbrev Items (D M I : Type) := D ⊕ (D × M × I)

def par (T : Fork D M V I L) : Items D M I → Nodes D M V
  | .inl _ => .inl ()
  | .inr (i,j,k) => .inr (i,j,T.parent k)

def kid (T : Fork D M V I L) : Items D M I → M → Nodes D M V
  | .inl i, j => .inr (i,j,T.root)
  | .inr (i,j,k), l => .inr (i,j,T.child k l)

theorem distinct_graft (i : Items D M I) : Function.Injective (kid T i) := by
  rcases i with i|⟨i,k,l⟩
  · intro a b e
    simpa [kid] using e
  intro a b e
  exact T.distinct l (by simpa [kid] using e)

theorem separate (i : Items D M I) (j : M) : par T i ≠ kid T i j := by
  rcases i with i|⟨i,k,l⟩
  · simp [par,kid]
  simp [par,kid,T.apart]

theorem out_graft (f : Nodes D M V → ℝ) (h : ∀ v, 0 ≤ f v) :
    ∑ i, f (par T i) ≤ Fintype.card D * ∑ v, f v := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_unique,par,
    sum_const,card_univ,nsmul_eq_mul,mul_add,mul_sum]
  refine add_le_add le_rfl (sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_)))
  rw [← mul_sum]
  exact T.outgoing (fun v => f (.inr (i,j,v))) (fun v => h _)

theorem in_graft (f : Nodes D M V → ℝ) (h : ∀ v, 0 ≤ f v) :
    f (.inl ()) + ∑ i, ∑ j, f (kid T i j) ≤ ∑ v, f v := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_unique,kid]
  refine add_le_add le_rfl ?_
  rw [← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  exact sum_le_sum fun j _ => T.incoming (fun v => f (.inr (i,j,v))) (fun v => h _)

def amplify (w : D → Option M) (x : D → M → V → ℝ) : Nodes D M V → ℝ
  | .inl _ => 1
  | .inr (i,j,v) => stepWeight D (w i) j * x i j v

theorem amp_mass [Nonempty D] [Nonempty M] (w : D → Option M) (x : D → M → V → ℝ)
    (e : ∀ i j, ∑ v, x i j v ^ 2 = a) :
    ∑ v, amplify w x v ^ 2 = 1+a := by
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_prod_type,
    amplify,mul_pow,← mul_sum,e,weight_mul,one_pow]

theorem amp_parent [Nonempty D] [Nonempty M] (w : D → Option M) (x : D → M → V → ℝ)
    (e : ∀ i j, ∑ k, x i j (T.parent k) ^ 2 = a) :
    ∑ k, amplify w x (par T k) ^ 2 = Fintype.card D+a := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,par,
    amplify,mul_pow,← mul_sum,e,weight_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one]

end Deletion

#print axioms Deletion.distinct_graft
#print axioms Deletion.separate
#print axioms Deletion.out_graft
#print axioms Deletion.in_graft
#print axioms Deletion.amp_mass
#print axioms Deletion.amp_parent
