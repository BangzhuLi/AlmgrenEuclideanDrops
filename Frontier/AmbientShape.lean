module

public import Frontier.AmbientGraph

@[expose] public section

/-! Ambient derivatives of normalized graph normals at a tangent origin. -/
open Set Filter Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {p u : Model.X n} {r : ℝ}

/-- Normalization preserves a tangential derivative at a unit vector. -/
theorem normal_derivative_eq_of_unit {φ : Model.X n → ℝ}
    (hunit : ‖gradient φ p‖ = 1)
    {D : Model.X n →L[ℝ] Model.X n}
    (hd : HasFDerivAt (gradient φ) D p)
    (ht : ∀ v, inner ℝ (gradient φ p) (D v) = 0) :
    fderiv ℝ (Model.normal φ) p = D := by
  let a := fun y => ‖gradient φ y‖⁻¹
  have hne := norm_ne_zero_iff.mp (show ‖gradient φ p‖ ≠ 0 by rw [hunit]; exact one_ne_zero)
  have ha : DifferentiableAt ℝ a p :=
    (hd.differentiableAt.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)
  have hN : DifferentiableAt ℝ (Model.normal φ) p := ha.smul hd.differentiableAt
  have hum : ∀ᶠ y in 𝓝 p, ‖Model.normal φ y‖ = 1 := by
    filter_upwards [hd.continuousAt.eventually_ne hne] with y hy
    rw [Model.normal,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have he : Model.normal φ p = gradient φ p := by simp [Model.normal,hunit]
  have hder (v : Model.X n) : fderiv ℝ (Model.normal φ) p v =
      D v + fderiv ℝ a p v • gradient φ p := by
    have h : fderiv ℝ (Model.normal φ) p v =
        a p • D v + fderiv ℝ a p v • gradient φ p :=
      DFunLike.congr_fun (ha.hasFDerivAt.fun_smul hd).fderiv v
    simpa only [show a p = 1 by simp [a,hunit],one_smul] using h
  apply ContinuousLinearMap.ext
  intro v
  have h := unit_derivative_tangent hN.hasFDerivAt hum v
  rw [he,hder,inner_add_right,ht,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hunit,one_pow,mul_one,zero_add] at h
  rw [hder,h,zero_smul,add_zero]

theorem ambientGraphLevel_normal_derivative (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u)
    {A : tangentSpace u →L[ℝ] tangentSpace u}
    (hd : HasFDerivAt (gradient (tangentHeight K p u)) A 0) :
    fderiv ℝ (Model.normal (ambientGraphLevel K p hp.2.1)) p =
      (tangentSpace u).subtypeL.comp (A.comp (chartCoordinate hp.2.1)) := by
  let B := chartCoordinate hp.2.1
  let U := tangentHeight K p u
  have hB : HasFDerivAt (fun y => B (y-p)) B p := by
    simp only [map_sub]
    exact B.hasFDerivAt.sub_const _
  have h0 : HasFDerivAt (gradient U) A (B (p-p)) := by
    rw [sub_self,map_zero]
    exact hd
  have hg : HasFDerivAt (gradient (ambientGraphLevel K p hp.2.1))
      ((tangentSpace u).subtypeL.comp (A.comp B)) p := by
    apply (((tangentSpace u).subtypeL.hasFDerivAt.comp p (h0.comp p hB)).const_add u).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r/4) (x := p))]
      with y hy
    exact ambientGraphLevel_gradient hk hr hs hp hy
  refine normal_derivative_eq_of_unit ?_ hg ?_
  · rw [(ambientGraphLevel_center hk hr hs hp).2,hp.2.1]
  · intro y
    rw [(ambientGraphLevel_center hk hr hs hp).2]
    exact (A (B y)).2

theorem ambientGraphLevel_normal_scalar (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u)
    {c : ℝ}
    (hd : HasFDerivAt (gradient (tangentHeight K p u))
      (c • ContinuousLinearMap.id ℝ (tangentSpace u)) 0) :
    (fderiv ℝ (Model.normal (ambientGraphLevel K p hp.2.1)) p).toLinearMap =
      c • P u := by
  rw [ambientGraphLevel_normal_derivative hk hr hs hp hd]
  rfl

end Crossing.Contact
end
