import MirrorMix

noncomputable section
open scoped Classical
open Finset Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
namespace Deletion

variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ} {T : Fork D M V I L}

def wave (a b p q : ℝ) (w : Option M) (x y : M → ℝ) :=
  (a*p+b*proj w x)*(a*q+b*proj w y) - (a*p*(a*q) + b^2/Fintype.card M * (x ⬝ᵥ y))

theorem root_wave [Nonempty M] (a b p q : ℝ) (w : Option M) (x y : M → ℝ) :
    wave a b p q none (rotateLabel w x) (rotateLabel w y) = wave a b p q w x y := by
  rw [wave,wave,rotate_proj,rotate_proj,rotateLabel,mirror_dot]

def mixRows (w : Option M) (x : M → V → ℝ) (j : M) (v : V) :=
  rotateLabel w (fun l => x l v) j

theorem mix_proj (z w : Option M) (p : M → ℝ) (x : M → M → ℝ) (a b : ℝ) :
    (fun j => a*rotateLabel z p j + b*proj w (mixRows z x j)) =
      rotateLabel z (fun j => a*p j + b*proj w (x j)) := by
  have e : (fun j => a*p j + b*proj w (x j)) =
      a • p + b • ∑ r, direction w r • (fun j => x j r) := by
    ext j
    simp [proj,Finset.sum_apply]
  rw [e,map_add,map_smul,map_smul,map_sum]
  ext j
  simp [proj,mixRows,Finset.sum_apply]

theorem mixed_dot (z : Option M) (x y : M → V → ℝ) :
    ∑ j, mixRows z x j ⬝ᵥ mixRows z y j = ∑ j, x j ⬝ᵥ y j := by
  unfold dotProduct
  rw [sum_comm,sum_comm (f:=fun j v => x j v * y j v)]
  exact sum_congr rfl fun v _ => mirror_dot _ (fun j => x j v) (fun j => y j v)

theorem mixed_wave (a b : ℝ) (p q : M → ℝ) (z w : Option M) (x y : M → M → ℝ) :
    ∑ j, wave a b (rotateLabel z p j) (rotateLabel z q j) w (mixRows z x j) (mixRows z y j) =
    ∑ j, wave a b (p j) (q j) w (x j) (y j) := by
  have u := congrFun (mix_proj z w p x a b)
  have v := congrFun (mix_proj z w q y a b)
  simp only [wave,sum_sub_distrib,sum_add_distrib,← mul_sum,mixed_dot,u,v]
  have e : ∑ j, a*rotateLabel z p j * (a*rotateLabel z q j) =
      ∑ j, a*p j * (a*q j) := by
    simp only [mul_mul_mul_comm a _ a _,← mul_sum]
    exact congrArg (fun t => a*a*t) (mirror_dot _ p q)
  rw [e]
  exact congrArg (fun t => t - _) (mirror_dot _ (fun j => a*p j + b*proj w (x j))
    (fun j => a*q j + b*proj w (y j)))

def song (T : Fork D M V I L) (a b : ℝ) (w : I → Option M) (x y : V → ℝ) :=
  ∑ i, wave a b (x (T.parent i)) (y (T.parent i)) (w i)
    (fun j => x (T.child i j)) (fun j => y (T.child i j))

theorem mixed_song (T : Fork D M V I L) (a b : ℝ) (w : I → Option M) (z : Option M)
    (x y : M → V → ℝ) :
    ∑ j, song T a b w (mixRows z x j) (mixRows z y j) =
      ∑ j, song T a b w (x j) (y j) := by
  unfold song
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => mixed_wave a b
    (fun j => x j (T.parent i)) (fun j => y j (T.parent i)) z (w i)
    (fun j l => x j (T.child i l)) (fun j l => y j (T.child i l))

end Deletion

#print axioms Deletion.root_wave
#print axioms Deletion.mix_proj
#print axioms Deletion.mixed_dot
#print axioms Deletion.mixed_wave
#print axioms Deletion.mixed_song
