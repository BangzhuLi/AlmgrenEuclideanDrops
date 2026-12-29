module

public import Frontier.GeneralDrops
public import Mathlib.Tactic.Module

@[expose] public section

/-! Triangular volume-preserving shears. A reflection conjugates each shear
to its inverse, so its determinant has absolute value one. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {u v x y : Model.X n} {t a b m : ℝ}
variable {g : Model.X n → ℝ} {V : ℝ}

def shearLin (u v : Model.X n) (t : ℝ) : Model.X n →ₗ[ℝ] Model.X n where
  toFun x := x + (t * inner ℝ v x) • u
  map_add' x y := by rw [inner_add_right]; module
  map_smul' c x := by simp only [real_inner_smul_right, RingHom.id_apply]; module

theorem shearLin_apply (u v : Model.X n) (t : ℝ) (x : Model.X n) :
    shearLin u v t x = x + (t * inner ℝ v x) • u := rfl

theorem shearLin_inv (h : inner ℝ u v = 0) (t : ℝ) (x : Model.X n) :
    shearLin u v (-t) (shearLin u v t x) = x := by
  rw [shearLin_apply,shearLin_apply,inner_add_right,real_inner_smul_right,
    show inner ℝ v u = 0 by rw [real_inner_comm,h],mul_zero,add_zero]
  module

def shearEquiv (h : inner ℝ u v = 0) (t : ℝ) : Model.X n ≃L[ℝ] Model.X n :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := shearLin u v t
      invFun := shearLin u v (-t)
      left_inv := shearLin_inv h t
      right_inv := fun x => by
        change shearLin u v t (shearLin u v (-t) x) = x
        simpa only [neg_neg] using shearLin_inv h (-t) x }

theorem shear_apply (h : inner ℝ u v = 0) (t : ℝ) (x : Model.X n) :
    shearEquiv h t x = x + (t * inner ℝ v x) • u := rfl

theorem shear_abs_det (hu : ‖u‖ = 1) (h : inner ℝ u v = 0) (t : ℝ) :
    |LinearMap.det (shearLin u v t)| = 1 := by
  let R := shearLin u u (-2)
  have hR : R.comp R = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [R,LinearMap.comp_apply,shearLin_apply,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hu,LinearMap.id_apply]
    module
  have hi : (shearLin u v (-t)).comp (shearLin u v t) = LinearMap.id :=
    LinearMap.ext (shearLin_inv h t)
  have he : R.comp (shearLin u v t) = (shearLin u v (-t)).comp R := by
    apply LinearMap.ext
    intro x
    simp only [R,LinearMap.comp_apply,shearLin_apply,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hu,show inner ℝ v u = 0 by rw [real_inner_comm,h]]
    module
  have h₁ := congrArg LinearMap.det hR
  have h₂ := congrArg LinearMap.det hi
  have h₃ := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at h₁ h₂
  rw [LinearMap.det_comp,LinearMap.det_comp,mul_comm _ (LinearMap.det R)] at h₃
  have hn : LinearMap.det R ≠ 0 := by intro heq; simp [heq] at h₁
  rw [← mul_left_cancel₀ hn h₃] at h₂
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,sq,h₂,one_pow])

theorem shear_preserving (hu : ‖u‖ = 1) (h : inner ℝ u v = 0) (t : ℝ) :
    MeasurePreserving (shearEquiv h t) volume volume := by
  refine ⟨(shearEquiv h t).continuous.measurable,?_⟩
  have hd := shear_abs_det hu h t
  have hn : LinearMap.det (shearLin u v t) ≠ 0 := abs_pos.mp (by rw [hd]; exact zero_lt_one)
  change Measure.map (shearLin u v t) volume = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,hd,inv_one,
      ENNReal.ofReal_one,one_smul]

theorem shear_volume (hu : ‖u‖ = 1) (h : inner ℝ u v = 0) (t : ℝ)
    (hk : IsCompact K) : volume (shearEquiv h t '' K) = volume K := by
  have hh := (shear_preserving hu h t).measure_preimage
    (hk.image (shearEquiv h t).continuous).measurableSet.nullMeasurableSet
  rw [preimage_image_eq _ (shearEquiv h t).injective] at hh
  exact hh.symm

theorem shear_directions (hn : 2 ≤ n) :
    ∃ u v : Model.X n, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  refine ⟨EuclideanSpace.single i 1,EuclideanSpace.single j 1,by simp,by simp,?_⟩
  simp [EuclideanSpace.inner_single_left, hij]

end Crossing.Contact
end
