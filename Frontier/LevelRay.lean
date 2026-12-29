module

public import LiMath.Analysis.ImplicitRay
public import Frontier.RayChart

@[expose] public section

open Set Filter
open scoped Topology
noncomputable section

namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K : Set X} {N : X → X} {F : X → ℝ} {y z : X}

private theorem level_ray_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) :
    HasDerivAt (deriv f) (deriv (deriv f) 0) 0 := by
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hf.fderiv_right (by decide)
  have h : ContDiffAt ℝ 1 (deriv f) 0 :=
    hdf.clm_apply (contDiffAt_const (c := (1:ℝ)))
  exact (h.differentiableAt (by decide)).hasDerivAt

/-- A level surface with a transverse chord admits the radial chart used
by the moving-pair construction. The scalar parameter is solved locally. -/
theorem ray_chart_of_level_fderiv (hf : ContDiffAt ℝ 2 F y) (hy : F y = 0)
    (hg : HasFDerivAt F (innerSL ℝ (N y)) y)
    (hlevel : ∀ᶠ p in 𝓝 y, F p = 0 → Outer K p (N p))
    (hz : inner ℝ (N y) (z-y) < 0) : RayChart K N y z := by
  intro θ hθ w
  let P : ℝ × ℝ → X := fun p => z + p.2⁻¹ • (θ • (y-z) + p.1 • w)
  have hp0 : P (0,θ) = y := by
    simp only [P, zero_smul, add_zero, inv_smul_smul₀ hθ.ne', add_sub_cancel]
  have hp : ContDiffAt ℝ 2 P (0,θ) := by
    unfold P
    fun_prop (disch := exact hθ.ne')
  let G : ℝ × ℝ → ℝ := F ∘ P
  have hG : ContDiffAt ℝ 2 G (0,θ) :=
    (show ContDiffAt ℝ 2 F (P (0,θ)) by rwa [hp0]).comp (0,θ) hp
  have hg0 : G (0,θ) = 0 := by simp only [G,Function.comp_apply,hp0,hy]
  have hnz : deriv (fun r => G (0,r)) θ ≠ 0 := by
    have hprim : HasDerivAt (fun r => P (0,r))
        ((-(θ^2)⁻¹) • (θ • (y-z))) θ := by
      simpa only [P,zero_smul,add_zero] using
        ((hasDerivAt_inv hθ.ne').smul_const (θ • (y-z))).const_add z
    have hh : HasDerivAt (fun r => G (0,r))
        (inner ℝ (N y) ((-(θ^2)⁻¹) • (θ • (y-z)))) θ :=
      hg.comp_hasDerivAt_of_eq θ hprim hp0.symm
    have hyz : inner ℝ (N y) (y-z) ≠ 0 := by
      rw [← neg_sub, inner_neg_right]
      exact neg_ne_zero.mpr hz.ne
    rw [hh.deriv, real_inner_smul_right, real_inner_smul_right]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hθ.ne')))
      (mul_ne_zero hθ.ne' hyz)
  obtain ⟨r,hr,hr2,hroot⟩ := LiMath.Analysis.implicit_ray_deriv hG hg0 hnz
  let Y : ℝ → X := fun t => P (t,r t)
  have hY : Y 0 = y := by simp only [Y,hr,hp0]
  have hY2 : ContDiffAt ℝ 2 Y 0 := by
    have hpr : ContDiffAt ℝ 2 P (0,r 0) := by rwa [hr]
    change ContDiffAt ℝ 2 (P ∘ (fun t => (t,r t))) 0
    exact hpr.comp 0 (contDiffAt_id.prodMk hr2)
  refine ⟨Y,deriv Y,_,r,deriv r,_,hY,hr,level_ray_deriv2 hY2,level_ray_deriv2 hr2,?_⟩
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), F (Y t) = 0 → Outer K (Y t) (N (Y t)) :=
    hY2.continuousAt.eventually (by rwa [hY])
  have hrne : ∀ᶠ t in 𝓝 (0:ℝ), r t ≠ 0 :=
    hr2.continuousAt.eventually_ne (by rw [hr]; exact hθ.ne')
  filter_upwards [hnear, hroot, hrne, hY2.eventually (by decide), hr2.eventually (by decide)]
    with t hout ht hne hYt hrt
  refine ⟨hout ht, (hYt.differentiableAt (by decide)).hasDerivAt,
    (hrt.differentiableAt (by decide)).hasDerivAt, ?_⟩
  simp only [Y,P,add_sub_cancel_left,smul_inv_smul₀ hne]

/-- Gradient version. Completeness enters only through the Riesz representation
used in the definition of the gradient. -/
theorem ray_chart_of_level [CompleteSpace X] (hf : ContDiffAt ℝ 2 F y) (hy : F y = 0)
    (hg : HasGradientAt F (N y) y)
    (hlevel : ∀ᶠ p in 𝓝 y, F p = 0 → Outer K p (N p))
    (hz : inner ℝ (N y) (z-y) < 0) : RayChart K N y z :=
  ray_chart_of_level_fderiv hf hy hg.hasFDerivAt hlevel hz

end Crossing.Contact
end

