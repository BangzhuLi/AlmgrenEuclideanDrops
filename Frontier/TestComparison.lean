import Frontier.LocalJet
import Frontier.LocalFluxMeasure

/-! Uniqueness of the restriction of a positive distribution on every
open overlap. No ambient total-mass assumption. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

variable {ν : Measure (Model.X n)} [μ.Regular] [ν.Regular]

theorem open_measure_le_of_inner_tests (ho : IsOpen V)
    (ht : ∀ f : Model.X n → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ V →
      (∫ y, f y ∂μ) = ∫ y, f y ∂ν) :
    μ V ≤ ν V := by
  by_cases htop : ν V = ⊤
  · rw [htop]; exact le_top
  rw [ho.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hKV => iSup_le fun hK => ?_
  obtain ⟨U,hU,hKU,hUV,hc⟩ := exists_open_between_and_isCompact_closure hK ho hKV
  obtain ⟨g,hg,hb,hs,hgk⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) hU hK.isClosed hKU
  have hgc : HasCompactSupport g := by
    change IsCompact (closure (Function.support g))
    rwa [hs]
  have hgv : tsupport g ⊆ V := by
    change closure (Function.support g) ⊆ V
    rwa [hs]
  have hk' : Integrable (K.indicator (1 : Model.X n → ℝ)) μ :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hv' : Integrable (V.indicator (1 : Model.X n → ℝ)) ν :=
    (integrable_indicator_iff ho.measurableSet).mpr (integrableOn_const htop)
  have h₁ : μ.real K ≤ ∫ y, g y ∂μ := by
    rw [← integral_indicator_one hK.measurableSet]
    apply integral_mono hk' (hg.continuous.integrable_of_hasCompactSupport hgc)
    intro y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy,Pi.one_apply,(hgk y).mp hy]
    rw [indicator_of_notMem hy]
    exact (hb ⟨y,rfl⟩).1
  have h₂ : (∫ y, g y ∂ν) ≤ ν.real V := by
    rw [← integral_indicator_one ho.measurableSet]
    apply integral_mono (hg.continuous.integrable_of_hasCompactSupport hgc) hv'
    intro y
    by_cases hy : y ∈ V
    · rw [indicator_of_mem hy,Pi.one_apply]
      exact (hb ⟨y,rfl⟩).2
    rw [indicator_of_notMem hy]
    exact le_of_eq (notMem_tsupport_iff_eventuallyEq.mp (mt (@hgv y) hy)).eq_of_nhds
  rw [ht g hg hgc hgv] at h₁
  exact (ENNReal.toReal_le_toReal hK.measure_lt_top.ne htop).mp (h₁.trans h₂)

end Crossing.Contact
end
