module

public import Frontier.TubeControl
public import Frontier.TiltRegular
public import Frontier.TubeProjection

@[expose] public section

/-! Smooth strictly convex levels with quantitative Euler control. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

variable {k : Model.X n → ℝ} {h : ℝ}

/-- Smooth the signed support, then add the quadratic (h/2)‖x‖². -/
def tubeLevel (K : Set (Model.X n)) (k : Model.X n → ℝ) (h : ℝ) :=
  levelTilt (potentialMoll volume k (signedSupport K) h) h

theorem tubeLevel_smooth_strict (hn : 1 ≤ n) (hk : Model.body K)
    (hp : ContDiff ℝ ∞ k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h) :
    ContDiff ℝ ∞ (tubeLevel K k h) ∧
    ∀ x w : Model.X n,
      h * ‖w‖^2 ≤ inner ℝ (fderiv ℝ (gradient (tubeLevel K k h)) x w) w := by
  obtain ⟨hf,hc,_⟩ := signed_potentialMoll_smooth hn hk hp hs hpos hm hh
  exact ⟨levelTilt_smooth hf h,levelTilt_hessian (hf.of_le (by norm_num)) hc h⟩

/-- Uniform control of the actual normal divergence, on an open band,
for every admissible kernel, at every center. -/
theorem tubeLevel_residual (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hg : LocallyLipschitz g)
    (he : ∀ᵐ p ∂(hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K),
      signedMean K p + g p = a) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ k : Model.X n → ℝ, ContDiff ℝ 2 k →
      Function.support k ⊆ ball 0 1 → (∀ z, 0 ≤ k z) → (∫ z, k z) = 1 →
      ∀ h : ℝ, 0 < h → h < δ → ∀ x, |signedSupport K x| < r/8 →
        1/2 ≤ ‖gradient (tubeLevel K k h) x‖ ∧
        |Model.divField (Model.normal (tubeLevel K k h)) x + g x - a| ≤
          M * (|signedSupport K x| + h) := by
  obtain ⟨C,hC,hE⟩ := signed_euler_tube_ae hn hk hr hs hg he
  obtain ⟨L,hL⟩ := signed_moll_tube_lipschitz hn hk hr hs hg
  obtain ⟨R,hR,hbound⟩ := signed_tube_controls hn hk hr hs hg a
  let B := 2/r
  have hB : 0 < B := by unfold B; positivity
  let A := (n : ℝ) + (2*(B + R) + B)*B + 1 + (B + R)*R
  have hA : 0 < A := by unfold A; positivity
  refine ⟨2*(C + L + A),min (r/8) ((1/2)/(B+R)),by positivity,by positivity,?_⟩
  intro k hp hsup hpos hm h hh hsmall x hx
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hsmall
  have hband : |signedSupport K x| + h < r/4 := by linarith only [hs₁,hx]
  have hc : -(r/2) < signedSupport K x - h := by
    linarith only [hr,hband,neg_le_abs (signedSupport K x)]
  have hu := ((signed_collar hn hk hr hs).2.1 x (by
    change -(r/2) < signedSupport K x
    linarith only [hc,hh])).1
  obtain ⟨hxR,hgR⟩ := hbound x (by linarith only [hband,hh])
  let F := potentialMoll volume k (signedSupport K) h
  have hf : ContDiff ℝ 2 F := (smooth_potential_moll (μ := volume)
    (signedSupport_lipschitz hn hk) (signedSupport_convex hn hk) hp hsup hpos hm hh).1
  have hd := (smooth_gradient_C1 hf).differentiable one_ne_zero x
  have ht := signed_moll_euler_bound hn hk hr hs hL hC
    (hE.mono fun _ h' => h'.2) hp hsup hpos hm hh hband
  have hy := signed_moll_gradient_bound hn hk hr hs hp hsup hpos hm hh hc
  have hb : (B+R)*h ≤ 1/2 := by
    rw [mul_comm]; exact ((lt_div_iff₀ (by positivity)).mp hs₂).le
  rw [abs_sub_comm] at hgR
  change |Model.divField (gradient F) x + g x - a| ≤ _ at ht
  rw [show Model.divField (gradient F) x + g x - a =
    Model.divField (gradient F) x - (a-g x) by ring] at ht
  obtain ⟨h₁,h₂⟩ := tilt_curvature_error hd hu hh hB.le hxR hgR hy hb ht
    (fun _ hz => signed_moll_project hn hk hr hs hp hsup hpos hm hh hc hz)
  have hgrad : gradient (tubeLevel K k h) = fun y => gradient F y + h • y :=
    levelTilt_gradient (hf.differentiable (by decide)) h
  unfold Model.normal
  rw [hgrad,show ∀ b : ℝ, b + g x - a = b - (a - g x) by intro; ring]
  refine ⟨h₁,h₂.trans ?_⟩
  change 2 * (C * (|signedSupport K x| + h) + L * h + A*h) ≤ _
  linarith only [mul_nonneg (add_nonneg L.coe_nonneg hA.le) (abs_nonneg (signedSupport K x))]

end Crossing.Contact
end
