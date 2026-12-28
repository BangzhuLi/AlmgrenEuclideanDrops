import Frontier.MixedTest

/-! The right side of the mixed test formula is an ordinary finite integral. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

theorem inner_hessian_test_integrable (hp : LocallyLipschitzOn (interior S) ψ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ interior S) (v w : Model.X n) :
    Integrable (fun y => fderiv ℝ (fderiv ℝ f) y v w * ψ y) volume := by
  obtain ⟨K,hK,hi,ho⟩ := exists_compact_between (show IsCompact (tsupport f) from hc)
    isOpen_interior hs
  obtain ⟨L,hl⟩ := (hp.mono ho).exists_lipschitzOnWith_of_compact hK
  obtain ⟨φ,hφ,he⟩ := hl.extend_real
  have h₁ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 0 (fun y => fderiv ℝ (fderiv ℝ f) y v w) :=
    (h₂.clm_apply contDiff_const).clm_apply contDiff_const
  let g := fun y => fderiv ℝ (fderiv ℝ f) y v w
  have hgc : HasCompactSupport g := by
    refine ((hc.fderiv ℝ).fderiv ℝ).mono ?_
    intro y hy hz
    change fderiv ℝ (fderiv ℝ f) y = 0 at hz
    exact hy (by simp only [g,hz,zero_apply])
  have hg : Integrable (fun y => g y * φ y) volume :=
    (h₃.continuous.mul hφ.continuous).integrable_of_hasCompactSupport
      (hgc.mul_right (f' := φ))
  refine hg.congr (Eventually.of_forall fun y => ?_)
  change fderiv ℝ (fderiv ℝ f) y v w * φ y = fderiv ℝ (fderiv ℝ f) y v w * ψ y
  by_cases hy : y ∈ tsupport f
  · rw [he (interior_subset (hi hy))]
  have hz : y ∉ tsupport (fderiv ℝ f) := fun h => hy (tsupport_fderiv_subset ℝ h)
  rw [fderiv_of_notMem_tsupport ℝ hz,zero_apply,zero_apply,zero_mul,zero_mul]

end Crossing.Contact
end
