import Frontier.JetPolar

/-! Second distributional derivatives against compact C² scalar tests. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

theorem test_directional_supported (hc : HasCompactSupport f) (v : Model.X n) :
    HasCompactSupport (fun y => fderiv ℝ f y v) ∧
    tsupport (fun y => fderiv ℝ f y v) ⊆ tsupport f := by
  have hs : tsupport (fun y => fderiv ℝ f y v) ⊆ tsupport f := by
    refine closure_minimal ?_ (isClosed_tsupport f)
    intro y hy
    by_contra hn
    exact hy (by change fderiv ℝ f y v = 0; rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply])
  exact ⟨IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hs,hs⟩

theorem directional_second_test (hf : ContDiff ℝ 2 f) (v w x : Model.X n) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w =
      fderiv ℝ (fderiv ℝ f) x w v := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he := ((hd.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const v x (𝕜 := ℝ))).fderiv
  simp [he]

theorem lipschitz_second_test (hp : LipschitzWith L φ) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (v w : Model.X n) :
    - (∫ y, fderiv ℝ f y v * inner ℝ (gradient φ y) w) =
        ∫ y, fderiv ℝ (fderiv ℝ f) y w v * φ y := by
  let g (y : Model.X n) := fderiv ℝ f y v
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 g := hd.clm_apply contDiff_const
  have hgc : HasCompactSupport g := (test_directional_supported hc v).1
  obtain ⟨C,hC⟩ := hg.lipschitzWith_of_hasCompactSupport hgc one_ne_zero
  have he : (∫ y, fderiv ℝ f y v * inner ℝ (gradient φ y) w) =
      ∫ y, lineDeriv ℝ φ y w * g y := by
    apply integral_congr_ae
    filter_upwards [hp.ae_differentiableAt (μ := volume)] with y hy
    rw [inner_gradient_left, hy.lineDeriv_eq_fderiv, mul_comm]
  rw [he,hp.integral_lineDeriv_mul_eq hC hgc,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [(hg.differentiable one_ne_zero y).lineDeriv_eq_fderiv,map_neg,
    neg_mul,neg_neg,directional_second_test hf]

end Crossing.Contact
end
