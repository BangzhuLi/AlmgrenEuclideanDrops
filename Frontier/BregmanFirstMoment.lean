import Frontier.ConvexFirstMoment

/-! The same plan realizes both the gap and the Bregman infimum. -/

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}

/-- At finite potential integral a plan attaining the gap also minimizes
the Bregman cost. This version only needs finite convexity, even in the
absence of coercivity, smoothness or a second moment. -/
theorem gap_bregman_attained_first_moment
    (hg : ConvexOn ℝ univ g) (hk : IsCompact K)
    (he : MeasurableSet E) (hm : volume E = volume K)
    (hi : IntegrableOn id E) (hj : IntegrableOn g E) :
    ∃ π, Model.coupling K E π ∧ Integrable (Model.linearCost g) π ∧
      Model.gap g K E = (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        (∫ z, Model.linearCost g z ∂π) ∧
      Integrable (bregmanCost g) π ∧
      Model.bregman g K E = ENNReal.ofReal (∫ z, bregmanCost g z ∂π) := by
  obtain ⟨π,hπ,hli,hgap⟩ := gap_attained_first_moment hg hk he hm hi
  have hK : IntegrableOn g K := hg.locallyLipschitz.continuous.continuousOn.integrableOn_compact hk
  obtain ⟨hb,hb'⟩ := integral_bregmanCost hπ hK hj hli
  refine ⟨π,hπ,hli,hgap,hb,le_antisymm ?_ ?_⟩
  · rw [ofReal_integral_eq_lintegral_ofReal hb (coupling_bregman_nonneg hg hπ)]
    exact iInf₂_le π hπ
  · unfold Model.bregman
    refine le_iInf₂ fun ν hν => ?_
    obtain ⟨hbi,hbi'⟩ := integral_bregmanCost hν hK hj
      (coupling_linear_identity hg hk he hi hν).1
    change ENNReal.ofReal (∫ z, bregmanCost g z ∂π) ≤
      ∫⁻ z, ENNReal.ofReal (bregmanCost g z) ∂ν
    rw [← ofReal_integral_eq_lintegral_ofReal hbi (coupling_bregman_nonneg hg hν)]
    apply ENNReal.ofReal_le_ofReal
    have hh := (gap_le_iff_forall_couplings hg hk he hm hi).mp le_rfl ν hν
    linarith only [hb',hbi',hh,hgap]


end Crossing.Contact
end
