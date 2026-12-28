import Frontier.MixedGlobal

/-! A compactly supported test only sees a Lipschitz representative on a
neighborhood of its support. The original potential may be arbitrary outside S. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

theorem local_gradient_pair (hp : LocallyLipschitzOn (interior S) ψ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ interior S) (v w : Model.X n) :
    Integrable (fun y => fderiv ℝ f y v * inner ℝ (gradient ψ y) w) volume ∧
    - (∫ y, fderiv ℝ f y v * inner ℝ (gradient ψ y) w) =
        ∫ y, fderiv ℝ (fderiv ℝ f) y w v * ψ y := by
  obtain ⟨K,hK,hi,ho⟩ := exists_compact_between (show IsCompact (tsupport f) from hc)
    isOpen_interior hs
  obtain ⟨L,hl⟩ := (hp.mono ho).exists_lipschitzOnWith_of_compact hK
  obtain ⟨φ,hφ,he⟩ := hl.extend_real
  have e : (fun y => fderiv ℝ f y v * inner ℝ (gradient ψ y) w) =
      (fun y => fderiv ℝ f y v * inner ℝ (gradient φ y) w) := by
    funext y
    by_cases hy : y ∈ tsupport f
    · have hh : ψ =ᶠ[𝓝 y] φ := by
        filter_upwards [mem_interior_iff_mem_nhds.mp (hi hy)] with z hz
        exact he hz
      rw [inner_gradient_left,inner_gradient_left,hh.fderiv_eq]
    rw [fderiv_of_notMem_tsupport ℝ hy, zero_apply, zero_mul, zero_mul]
  have ht : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have ii := (directional_test_limit (E := univ) (Y := fun _ => gradient φ)
    (T := gradient φ) ht hc v w (fun _ => gradient_measurable φ)
    (fun _ => gradient_norm_le_lip hφ)
    (Eventually.of_forall (fun _ => tendsto_const_nhds))).1
  rw [integrableOn_univ] at ii
  rw [e,lipschitz_second_test hφ hf hc]
  refine ⟨ii,integral_congr_ae ?_⟩
  filter_upwards with y
  by_cases hy : y ∈ tsupport f
  · rw [he (interior_subset (hi hy))]
  have hz : y ∉ tsupport (fderiv ℝ f) := fun h => hy (tsupport_fderiv_subset ℝ h)
  rw [fderiv_of_notMem_tsupport ℝ hz,zero_apply,zero_apply,zero_mul,zero_mul]

end Crossing.Contact
end
