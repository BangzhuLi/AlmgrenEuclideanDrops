module

public import Frontier.WeightedShift

@[expose] public section

/-! Paper I §10.1. Compact tests on the joint law detect horizontal
distributional derivatives. The position derivative lies in the source
variable, even if target translations diverge. -/
open Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {Ω : Set (Model.X n)} {A : ℕ → Set (Model.X n)}
  {T : ℕ → Model.X n → Model.X n} {a φ : Model.X n → ℝ}
  {μ : Measure (Model.X n × Model.X n)}

/-- Every mixed derivative test used below is itself a continuous
compactly supported joint test. -/
theorem vague_directional_tendsto
    (h : ∀ G : Model.X n × Model.X n → ℝ, Continuous G → HasCompactSupport G →
      Tendsto (fun j => ∫ x in A j, G (x,T j x - x)) atTop (𝓝 (∫ p, G p ∂μ)))
    (ha : Continuous a) (hs : HasCompactSupport a)
    (hf : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : Model.X n) :
    Tendsto (fun j => ∫ x in A j, a (T j x - x) * fderiv ℝ φ x v)
      atTop (𝓝 (∫ p, a p.2 * fderiv ℝ φ p.1 v ∂μ)) := by
  refine h (fun p => a p.2 * fderiv ℝ φ p.1 v) ?_ ?_
  · exact (ha.comp continuous_snd).mul
      (((hf.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_const)
  apply HasCompactSupport.intro ((hc.fderiv ℝ).isCompact.prod hs.isCompact)
  rintro ⟨x,y⟩ hz
  by_cases hx : x ∈ tsupport (fderiv ℝ φ)
  · have hy : y ∉ tsupport a := fun h' => hz ⟨hx,h'⟩
    simp [(notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds]
  · simp [(notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds]

/-- Unit directions suffice, including the zero-dimensional case. -/
theorem horizontalConstant_of_unit
    (h : ∀ φ : Model.X n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v : Model.X n, ‖v‖ = 1 → (∫ p, a p.2 * fderiv ℝ φ p.1 v ∂μ) = 0) :
    HorizontalConstant μ a Ω := by
  intro f hf hc ho v
  by_cases hv : v = 0
  · simp [hv]
  have hpos := norm_pos_iff.mpr hv
  have he : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hpos).le,inv_mul_cancel₀ hpos.ne']
  have hz := h f hf hc ho _ he
  simp only [map_smul,smul_eq_mul,mul_left_comm (a _) ‖v‖⁻¹,integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (inv_pos.mpr hpos).ne'

/-- Direct form for C¹ source tests and a single continuous displacement
weight. Here `T` denotes the already recentered target map. -/
theorem horizontalConstant_of_vague_unit
    (h : ∀ G : Model.X n × Model.X n → ℝ, Continuous G → HasCompactSupport G →
      Tendsto (fun j => ∫ x in A j, G (x,T j x - x)) atTop (𝓝 (∫ p, G p ∂μ)))
    (ha : Continuous a) (hs : HasCompactSupport a)
    (he : ∀ φ : Model.X n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v : Model.X n, ‖v‖ = 1 →
        Tendsto (fun j => ∫ x in A j, a (T j x - x) * fderiv ℝ φ x v) atTop (𝓝 0)) :
    HorizontalConstant μ a Ω := by
  apply horizontalConstant_of_unit
  intro f hf hc ho v hv
  exact tendsto_nhds_unique (vague_directional_tendsto h ha hs hf hc v)
    (he f hf hc ho v hv)

end Crossing.Contact
end