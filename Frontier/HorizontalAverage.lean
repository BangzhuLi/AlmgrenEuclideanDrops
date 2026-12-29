module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Frontier.Model

@[expose] public section

/-! Smooth compact approximation for the two factors in a horizontal
test. The same estimate works for scalar and operator-valued data. -/
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {κ f : Model.X n → ℝ} {Ω : Set (Model.X n)} {r : ℝ}

theorem horizontal_kernel (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ κ : Model.X n → ℝ, ContDiff ℝ ∞ κ ∧ Function.support κ ⊆ ball 0 r ∧
      (∀ x, 0 ≤ κ x) ∧ ∫ x, κ x = 1 := by
  let φ : ContDiffBump (0 : Model.X n) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hi := φ.continuous.integrable_of_hasCompactSupport (μ := volume) φ.hasCompactSupport
  have hp : 0 < ∫ z, φ z := by
    rw [integral_pos_iff_support_of_nonneg φ.nonneg' hi,φ.support_eq]
    exact measure_ball_pos volume 0 hr
  let k := fun z => φ z / ∫ w, φ w
  refine ⟨k,φ.contDiff.div_const _,?_,fun _ => div_nonneg φ.nonneg hp.le,?_⟩
  · have hs : Function.support k ⊆ Function.support φ := by
      intro z hz he
      exact hz (by simp [k,he])
    exact hs.trans φ.support_eq.subset
  · unfold k
    rw [integral_div,div_self hp.ne']

section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {g : Model.X n → B}

def horizontalAverage (κ : Model.X n → ℝ) (g : Model.X n → B) : Model.X n → B :=
  κ ⋆[lsmul ℝ ℝ,volume] g

theorem horizontalAverage_norm_le (hs : Function.support κ ⊆ ball 0 r)
    (hn : ∀ x, 0 ≤ κ x) (hi : ∫ z, κ z = 1) (hg : Continuous g)
    {M : ℝ} (hb : ∀ x, ‖g x‖ ≤ M) (x : Model.X n) :
    ‖horizontalAverage κ g x‖ ≤ M := by
  have hM := (norm_nonneg _).trans (hb 0)
  rw [← dist_zero_right]
  apply dist_convolution_le hM hs hn hi hg.aestronglyMeasurable
  exact fun y _ => (dist_zero_right _).trans_le (hb y)

theorem horizontalAverage_tendsto {K : ℕ → Model.X n → ℝ} {R : ℕ → ℝ}
    (hs : ∀ j, Function.support (K j) ⊆ ball 0 (R j))
    (hn : ∀ j x, 0 ≤ K j x) (hi : ∀ j, ∫ z, K j z = 1)
    (hr : Tendsto R atTop (𝓝 0)) (hg : Continuous g) (x : Model.X n) :
    Tendsto (fun j => horizontalAverage (K j) g x) atTop (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x))
    (ε/2) (half_pos hε)
  filter_upwards [hr.eventually (gt_mem_nhds hd)] with j hj
  exact lt_of_le_of_lt (dist_convolution_le (half_pos hε).le (hs j) (hn j) (hi j)
    hg.aestronglyMeasurable (fun y hy => (hd' ((mem_ball.mp hy).trans hj)).le))
    (half_lt_self hε)
end

theorem horizontalAverage_smooth (hk : ContDiff ℝ ∞ κ)
    (hs : Function.support κ ⊆ ball 0 r) (hf : Continuous f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (horizontalAverage κ f) ∧ HasCompactSupport (horizontalAverage κ f) := by
  have hkc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    (hs.trans ball_subset_closedBall)
  exact ⟨hkc.contDiff_convolution_left _ hk hf.locallyIntegrable,hkc.convolution _ hc⟩

theorem horizontalAverage_support (hs : Function.support κ ⊆ ball 0 r) :
    tsupport (horizontalAverage κ f) ⊆ cthickening r (tsupport f) := by
  apply closure_minimal _ isClosed_cthickening
  apply (support_convolution_subset (lsmul ℝ ℝ)).trans
  rintro _ ⟨x,hx,y,hy,rfl⟩
  refine mem_cthickening_of_dist_le _ y _ _ (subset_closure hy) ?_
  simpa only [dist_eq_norm,add_sub_cancel_right] using
    (show ‖x‖ ≤ r from (mem_ball_zero_iff.mp (hs hx)).le)

theorem horizontalAverage_fderiv (hk : Continuous κ)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (x : Model.X n) :
    fderiv ℝ (horizontalAverage κ f) x =
      horizontalAverage κ (fderiv ℝ f) x := by
  unfold horizontalAverage
  rw [(hc.hasFDerivAt_convolution_right _ hk.locallyIntegrable hf x).fderiv]
  simp only [convolution_def]
  congr 1

end Crossing.Contact
end