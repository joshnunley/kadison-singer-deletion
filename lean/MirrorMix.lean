import Hard

noncomputable section
open scoped Classical
open Finset Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
namespace Deletion

variable {D M V I : Type} [Fintype D] [Fintype M] [Fintype V] [Fintype I]
variable {L : ℕ} {a b : ℝ} {T : Fork D M V I L}

def mirror (u : M → ℝ) : (M → ℝ) →ₗ[ℝ] (M → ℝ) where
  toFun x := x - ((2 / (u ⬝ᵥ u)) * (u ⬝ᵥ x)) • u
  map_add' x y := by rw [dotProduct_add,mul_add,add_smul]; abel
  map_smul' c x := by
    rw [dotProduct_smul,smul_eq_mul,mul_left_comm, RingHom.id_apply,smul_sub,smul_smul]

theorem mirror_dot (u x y : M → ℝ) :
    mirror u x ⬝ᵥ mirror u y = x ⬝ᵥ y := by
  by_cases h : u ⬝ᵥ u = 0
  · rw [dotProduct_self_eq_zero.mp h]
    simp [mirror]
  simp only [mirror,LinearMap.coe_mk,AddHom.coe_mk,sub_dotProduct,dotProduct_sub,
    dotProduct_smul,smul_dotProduct,smul_eq_mul]
  rw [dotProduct_comm x u]
  field_simp
  ring

theorem mirror_maps (x y : M → ℝ) (e : x ⬝ᵥ x = y ⬝ᵥ y) :
    mirror (x-y) x = y := by
  by_cases h : (x-y) ⬝ᵥ (x-y) = 0
  · have q := sub_eq_zero.mp (dotProduct_self_eq_zero.mp h)
    simp [mirror,q]
  have r : 2 / ((x-y) ⬝ᵥ (x-y)) * ((x-y) ⬝ᵥ x) = 1 := by
    rw [div_mul_eq_mul_div,div_eq_iff h,one_mul]
    simp only [sub_dotProduct,dotProduct_sub,dotProduct_comm y x]
    linarith
  simp only [mirror,LinearMap.coe_mk,AddHom.coe_mk,r,one_smul,sub_sub_cancel]

def rotateLabel (w : Option M) := mirror (direction w - direction none)

theorem rotate_proj [Nonempty M] (w : Option M) (x : M → ℝ) :
    proj none (rotateLabel w x) = proj w x := by
  have e (j : Option M) : direction j ⬝ᵥ direction j = 1 := by
    simpa [dotProduct,sq] using mass j
  change direction none ⬝ᵥ rotateLabel w x = direction w ⬝ᵥ x
  have h : rotateLabel w (direction w) = direction none :=
    mirror_maps _ _ ((e w).trans (e none).symm)
  rw [← h]
  exact mirror_dot _ _ _

end Deletion

#print axioms Deletion.mirror_dot
#print axioms Deletion.mirror_maps
#print axioms Deletion.rotate_proj
