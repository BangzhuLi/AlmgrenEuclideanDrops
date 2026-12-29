module

public import Frontier.GeometricGauss

@[expose] public section

/-! The shape operator of a regular sublevel set of a smooth function.
The auxiliary potential is the pressure minus the actual curvature.
No convexity is asserted for this potential. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {S : Set (Model.X n)} {f : Model.X n → ℝ}
    {x w : Model.X n} {h t : ℝ}

/-- The second fundamental form is the tangential Hessian divided by the
gradient norm. Only differentiability of the gradient at x is needed. -/
theorem level_shape_identity (hd : DifferentiableAt ℝ (gradient f) x)
    (hx : gradient f x ≠ 0) (hw : inner ℝ (Model.normal f x) w = 0) :
    ‖gradient f x‖ * inner ℝ (fderiv ℝ (Model.normal f) x w) w =
      inner ℝ (fderiv ℝ (gradient f) x w) w := by
  let r := fun y => ‖gradient f y‖
  have hr : DifferentiableAt ℝ r x := hd.norm ℝ hx
  have hN : DifferentiableAt ℝ (Model.normal f) x :=
    (hr.inv (norm_ne_zero_iff.mpr hx)).smul hd
  have he : (fun y => r y • Model.normal f y) = gradient f := by
    funext y
    by_cases hy : gradient f y = 0
    · simp [r,Model.normal,hy]
    · simp only [r,Model.normal,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),one_smul]
  have hD := (hr.hasFDerivAt.fun_smul hN.hasFDerivAt).fderiv
  rw [he] at hD
  rw [hD]
  change _ = inner ℝ (r x • fderiv ℝ (Model.normal f) x w +
    fderiv ℝ r x w • Model.normal f x) w
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hw,mul_zero,add_zero]

theorem level_shape_pos (hd : DifferentiableAt ℝ (gradient f) x)
    (hx : gradient f x ≠ 0) (hh : 0 < h)
    (hl : ∀ v, h * ‖v‖^2 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v)
    (hw : w ≠ 0) (ht : inner ℝ (Model.normal f x) w = 0) :
    0 < inner ℝ (fderiv ℝ (Model.normal f) x w) w := by
  have hp : 0 < h * ‖w‖^2 := mul_pos hh (pow_pos (norm_pos_iff.mpr hw) _)
  exact pos_of_mul_pos_right ((hp.trans_le (hl w)).trans_eq
    (level_shape_identity hd hx ht).symm) (norm_nonneg _)

/-- Stationarity with the true curvature, independently of the prescribed
external force. The lower bound is required only on the frontier. -/
theorem level_shape_stationary (c : ℝ) (hk : Model.body S)
    (hs : S = {y | f y ≤ t}) (hf : ContDiff ℝ ∞ f)
    (hn : ∀ y ∈ frontier S, gradient f y ≠ 0) (hh : 0 < h)
    (hl : ∀ y ∈ frontier S, ∀ v, h * ‖v‖^2 ≤ inner ℝ (fderiv ℝ (gradient f) y v) v) :
    Model.stationary (fun y => c - Model.divField (Model.normal f) y) S c := by
  let φ := fun y => f y - t
  have hφ : ContDiff ℝ ∞ φ := hf.sub contDiff_const
  have he : gradient φ = gradient f := by
    funext y
    have hdy := ((hf.differentiable (by norm_num)) y).hasFDerivAt.sub_const t
    exact congrArg (InnerProductSpace.toDual ℝ (Model.X n)).symm hdy.fderiv
  have heN : Model.normal φ = Model.normal f := by
    unfold Model.normal
    rw [he]
  have hgd : ContDiff ℝ 1 (gradient f) :=
    (InnerProductSpace.toDual ℝ (Model.X n)).symm.toContinuousLinearEquiv.contDiff.comp
      (hf.fderiv_right (by norm_num))
  let V := {y | gradient f y ≠ 0}
  have ho : IsOpen V := isOpen_ne_fun hgd.continuous continuous_const
  have hsub : ∀ y, y ∈ S ↔ φ y ≤ 0 := by
    intro y
    rw [hs,mem_ofPred_eq]
    exact sub_nonpos.symm
  refine stationary_iff_geometry.mpr ⟨hk,?_⟩
  intro y hy
  have hny := hn y hy
  have hz := (level_iff_frontier hk.1.isClosed hφ.continuous.continuousAt
    (show gradient φ y ≠ 0 by rw [he]; exact hny) (Eventually.of_forall hsub)).mpr hy
  refine ⟨V,φ,ho,hny,hφ.contDiffOn,hz,?_,?_,?_⟩
  · intro z hz'
    exact ⟨hsub z,by rw [he]; exact hz'⟩
  · rw [heN]
    intro w hw ht
    exact level_shape_pos (hgd.differentiable (by decide) y) hny hh (hl y hy) hw ht
  · rw [heN]
    exact add_sub_cancel _ _

/-- Smooth the actual curvature only away from the prescribed closed set.
A C² global extension is sufficient in the reciprocal stress bound. -/
theorem level_curvature_extension (hs : IsClosed S) (hf : ContDiff ℝ ∞ f)
    (hn : ∀ y ∈ S, gradient f y ≠ 0) :
    ∃ H : Model.X n → ℝ, ContDiff ℝ 2 H ∧ EqOn H (Model.divField (Model.normal f)) S := by
  let X := Model.X n
  let T : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  apply smooth_extension_of_local (k := 2) hs
  intro y hy
  refine ⟨Model.divField (Model.normal f),?_,Eventually.of_forall fun _ => rfl⟩
  have hd : ContDiffAt ℝ 3 (fderiv ℝ f) y := hf.contDiffAt.fderiv_right (by norm_num)
  have hg : ContDiffAt ℝ 3 (gradient f) y :=
    (InnerProductSpace.toDual ℝ (Model.X n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y hd
  have hN : ContDiffAt ℝ 3 (Model.normal f) y :=
    ((hg.norm ℝ (hn y hy)).inv (norm_ne_zero_iff.mpr (hn y hy))).smul hg
  have hD : ContDiffAt ℝ 2 (fderiv ℝ (Model.normal f)) y := hN.fderiv_right (by decide)
  have he : Model.divField (Model.normal f) = T ∘ fderiv ℝ (Model.normal f) := by
    funext z
    rw [divField_eq_traceDiv]
    rfl
  rw [he]
  exact T.contDiff.contDiffAt.comp y hD

/-- One C² extension of the boundary curvature works for all pressures. -/
theorem level_shape_smooth_curvature (hk : Model.body S)
    (hs : S = {y | f y ≤ t}) (hf : ContDiff ℝ ∞ f)
    (hn : ∀ y ∈ frontier S, gradient f y ≠ 0) (hh : 0 < h)
    (hl : ∀ y ∈ frontier S, ∀ v, h * ‖v‖^2 ≤ inner ℝ (fderiv ℝ (gradient f) y v) v) :
    ∃ H : Model.X n → ℝ, ContDiff ℝ 2 H ∧
      EqOn H (Model.divField (Model.normal f)) (frontier S) ∧
      ∀ c : ℝ, Model.stationary (fun y => c - H y) S c := by
  obtain ⟨H,hH,he⟩ := level_curvature_extension isClosed_frontier hf hn
  refine ⟨H,hH,he,?_⟩
  intro c
  obtain ⟨_,hp,hstat⟩ := level_shape_stationary c hk hs hf hn hh hl
  refine ⟨hk,hp,?_⟩
  intro y hy
  simp only [he hy]
  exact hstat y hy

end Crossing.Contact
end
