module

public import Frontier.StationaryBalance

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a m : ℝ} {π : Measure (Model.X n × Model.X n)}

/-- On translated targets, all couplings have nonpositive linear integral.
Only the comparison theorem and the convex support inequality enter. -/
theorem stationary_translate_linear_nonpos (hn : 1 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) (u : Model.X n)
    (hπ : Model.coupling K ((fun x => x + u) '' K) π) :
    (∫ z, Model.linearCost g z ∂π) ≤ 0 := by
  have hk := h.1.1
  have he : IsCompact ((fun x => x + u) '' K) := hk.image (continuous_id.add continuous_const)
  have hi := coupling_linear_integrable hk he.isBounded he.measurableSet hg hπ
  exact (linearCost_shift_le hc hπ hi (hg.continuous.continuousOn.integrableOn_compact hk) u
    (((smooth_gradient_C1 hg).continuous.inner continuous_const).continuousOn.integrableOn_compact hk)
    (volume_restrict_translation hk.measurableSet u)).trans_eq
      (stationary_direction_zero hn hg hc h u)

/-- An unnormalized transport infimum on a translate. -/
theorem stationary_translate_bregman (hn : 1 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) (u : Model.X n) :
    Model.energy g K + (Model.bregman g K ((fun x => x + u) '' K) : EReal) =
      Model.energy g ((fun x => x + u) '' K) := by
  let T := (fun x => x + u) '' K
  have hk := h.1.1
  have he : IsCompact T := hk.image (continuous_id.add continuous_const)
  have hpe : Model.perimeter T = Model.perimeter K := perimeter_translation K u
  have hf := geometric_finite_perimeter h
  have hft : Model.finitePerimeter T := ⟨he.measurableSet,by rw [hpe]; exact hf.2⟩
  have hb := stationary_bddBelow hn hg hc h
  have hi : IntegrableOn g K := hg.continuous.continuousOn.integrableOn_compact hk
  have hj : IntegrableOn g T := hg.continuous.continuousOn.integrableOn_compact he

  have hv : volume T = volume K := volume_translated hk.measurableSet u
  apply le_antisymm (stationary_bregman hn hg hc hb h he.isBounded hft hv)
  let d := (∫ x in T, g x) - ∫ x in K, g x
  have hd : ENNReal.ofReal d ≤ Model.bregman g K T := by
    refine le_iInf fun π => le_iInf fun hπ => ?_
    obtain ⟨hbπ,hint⟩ := integral_bregmanCost hπ hi hj
      (coupling_linear_integrable hk he.isBounded he.measurableSet hg hπ)
    have hnπ := stationary_translate_linear_nonpos hn hg hc h u hπ
    change ENNReal.ofReal d ≤ ∫⁻ z, ENNReal.ofReal (bregmanCost g z) ∂π
    rw [← ofReal_integral_eq_lintegral_ofReal hbπ (coupling_bregman_nonneg hc hπ), hint]
    apply ENNReal.ofReal_le_ofReal
    unfold d
    linarith only [hnπ]
  have hd' : (d : EReal) ≤ (Model.bregman g K T : EReal) := by
    apply le_trans _ (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hd)
    rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal']
    exact EReal.coe_le_coe (le_max_left _ _)
  change Model.energy g T ≤ Model.energy g K + (Model.bregman g K T : EReal)
  apply le_trans _ (add_le_add le_rfl hd')
  rw [energy_eq_real hft he.measure_lt_top.ne hb hj,
    energy_eq_real hf hk.measure_lt_top.ne hb hi, hpe, ← EReal.coe_add]
  apply EReal.coe_le_coe
  unfold d
  linarith

theorem perimeter_congr_ae (he : E =ᵐ[volume] K) : Model.perimeter E = Model.perimeter K := by
  unfold Model.perimeter Model.perimeterIn
  simp only [Measure.restrict_congr_set he]

theorem energy_congr_ae (g : Model.X n → ℝ) (he : E =ᵐ[volume] K) :
    Model.energy g E = Model.energy g K := by
  unfold Model.energy
  simp only [perimeter_congr_ae he, Measure.restrict_congr_set he, measure_congr he]

theorem bregman_target_congr_ae (g : Model.X n → ℝ) (K : Set (Model.X n))
    {T : Set (Model.X n)} (he : E =ᵐ[volume] T) :
    Model.bregman g K E = Model.bregman g K T := by
  unfold Model.bregman Model.coupling
  simp only [Measure.restrict_congr_set he]

/-- Sufficiency of translations in the equality statement, up to arbitrary
null changes, including representatives with unbounded null appendages. -/
theorem stationary_translate_equality (hn : 1 ≤ n) (hg : ContDiff ℝ 2 g)
    (hc : ConvexOn ℝ univ g) (h : StationaryGeometry g K a) (ht : Model.translate K E) :
    Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E := by
  obtain ⟨u,hu⟩ := ht
  rw [energy_congr_ae g hu,bregman_target_congr_ae g K hu]
  exact stationary_translate_bregman hn hg hc h u

end Crossing.Contact
end
