import Frontier.TraceMollTonelli

/-! The integrated trace identity uses the full convolution measure,
including the singular component on the original reduced boundary. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {k ζ ψ φ : Model.X n → ℝ} {r : ℝ} {L : ℝ≥0}
  {m : Measure (Model.X n)} {V U : Set (Model.X n)}

theorem measurable_weight_kernel_ofReal (hk : Continuous k) (hζ : Continuous ζ)
    (E : Set (Model.X n)) (r : ℝ) :
    Measurable (fun x => ENNReal.ofReal (∫ y in E, ζ y * (k (r⁻¹ • (y-x)) / r^n))) :=
  (measurable_weight_kernel_integral hk hζ E r).ennreal_ofReal

theorem TraceMeasureOn.potentialMoll_tonelli [SFinite m] (h : TraceMeasureOn V ψ m)
    (ho : IsOpen V) (hV : m V < ⊤) (he : EqOn ψ φ V)
    (hl : LipschitzWith L φ) (hv : ConvexOn ℝ univ φ)
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hζ : Continuous ζ) (hc : HasCompactSupport ζ) (hn : ∀ z, 0 ≤ ζ z)
    (hr : 0 < r) (hS : ∀ y ∈ tsupport ζ, closedBall y r ⊆ V)
    (E : Set (Model.X n)) :
    (∫⁻ y in E, ENNReal.ofReal (ζ y * LinearMap.trace ℝ (Model.X n)
        (fderiv ℝ (gradient (potentialMoll volume k φ r)) y).toLinearMap)) =
      ∫⁻ x, ENNReal.ofReal (∫ y in E, ζ y * (k (r⁻¹ • (y-x)) / r^n)) ∂m := by
  rw [← lintegral_weight_kernel_swap hk.continuous hs hp hζ hc hn hr hV hS E]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ tsupport ζ
  · rw [h.potentialMoll_trace ho he hl hv hk hs hp hm hr (hS y hy)]
  rw [image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul]

theorem TraceMeasureOn.potentialMoll_tonelli_eventually [SFinite m]
    (h : TraceMeasureOn V ψ m) (ho : IsOpen U) (hu : U ⊆ V) (hU : m U < ⊤)
    {Φ : ℕ → Model.X n → ℝ} {B : ℕ → ℝ≥0} {s : ℕ → ℝ}
    (he : ∀ᶠ i in atTop, EqOn ψ (Φ i) U)
    (hl : ∀ i, LipschitzWith (B i) (Φ i)) (hv : ∀ i, ConvexOn ℝ univ (Φ i))
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hζ : Continuous ζ) (hc : HasCompactSupport ζ) (hn : ∀ z, 0 ≤ ζ z)
    (hS : tsupport ζ ⊆ U) (hr : Tendsto s atTop (𝓝[>] 0)) :
    ∀ᶠ i in atTop, ∀ E : Set (Model.X n),
      (∫⁻ y in E, ENNReal.ofReal (ζ y * LinearMap.trace ℝ (Model.X n)
        (fderiv ℝ (gradient (potentialMoll volume k (Φ i) (s i))) y).toLinearMap)) =
      ∫⁻ x, ENNReal.ofReal (∫ y in E, ζ y * (k ((s i)⁻¹ • (y-x)) / (s i)^n)) ∂m := by
  obtain ⟨d,hd,hdU⟩ := hc.isCompact.exists_cthickening_subset_open ho hS
  have hr₀ : Tendsto s atTop (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
  filter_upwards [he,hr.eventually self_mem_nhdsWithin,hr₀.eventually (gt_mem_nhds hd)]
    with i hi hi₀ hir
  intro E
  refine (h.mono hu).potentialMoll_tonelli ho hU hi (hl i) (hv i) hk hs hp hm
    hζ hc hn hi₀ ?_ E
  intro y hy x hx
  exact hdU (mem_cthickening_of_dist_le _ _ _ _ hy ((mem_closedBall.mp hx).trans
    (le_of_lt (show s i < d from hir))))

end Crossing.Contact
end
