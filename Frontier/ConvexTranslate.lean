module

public import Frontier.TranslationEquality
public import Frontier.BodyPerimeter

@[expose] public section

/-! Sufficiency of translations for the Bregman equality under bounded
comparison. No smoothness of the potential or of the boundary is required. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {π : Measure (Model.X n × Model.X n)}

/-- A finite convex potential has bounded gradient on any compact source.
The estimate includes the default value at nondifferentiability points. -/
theorem convex_gradient_bounded_on_compact (hg : ConvexOn ℝ univ g) (hk : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ‖gradient g x‖ ≤ L := by
  obtain ⟨r,_,hr⟩ := hk.isBounded.subset_ball_lt 0 0
  obtain ⟨L,hL⟩ := hg.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Model.X n) r)
  refine ⟨L,L.coe_nonneg,?_⟩
  intro x hx
  change ‖(InnerProductSpace.toDual ℝ (Model.X n)).symm (fderiv ℝ g x)‖ ≤ L
  rw [LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitzOn ℝ
    (mem_of_superset (isOpen_ball.mem_nhds (hr hx)) ball_subset_closedBall) hL

theorem convex_direction_integrable (hg : ConvexOn ℝ univ g)
    (hk : IsCompact K) (u : Model.X n) :
    IntegrableOn (fun x => inner ℝ (gradient g x) u) K := by
  obtain ⟨L,_,hL⟩ := convex_gradient_bounded_on_compact hg hk
  have hm : Measurable (fun x => inner ℝ (gradient g x) u) :=
    (show Continuous (fun p : Model.X n × Model.X n => inner ℝ p.1 p.2)
      from continuous_fst.inner continuous_snd).measurable.comp
        ((Crossing.Alex.gradient_measurable g).prodMk measurable_const)
  have hi : IntegrableOn (fun _ => L * ‖u‖) K := integrableOn_const hk.measure_ne_top
  apply Integrable.mono' hi hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hL x hx) (norm_nonneg _))

/-- Bounded marginals suffice for every plan, including plans that are not
selected by the comparison inequality. -/
theorem coupling_linear_integrable_convex (hg : ConvexOn ℝ univ g)
    (hk : IsCompact K) (hb : Bornology.IsBounded E) (he : MeasurableSet E)
    (hπ : Model.coupling K E π) : Integrable (Model.linearCost g) π := by
  obtain ⟨L,hL0,hL⟩ := convex_gradient_bounded_on_compact hg hk
  have hm : Measurable (Model.linearCost g) :=
    (show Continuous (fun p : Model.X n × Model.X n => inner ℝ p.1 p.2)
      from continuous_fst.inner continuous_snd).measurable.comp
        (((Crossing.Alex.gradient_measurable g).comp measurable_fst).prodMk
          (measurable_snd.sub measurable_fst))
  obtain ⟨C,hC⟩ := (hk.prod hb.isCompact_closure).exists_bound_of_continuousOn
    (show Continuous (fun z : Model.X n × Model.X n => z.2 - z.1) from
      continuous_snd.sub continuous_fst).continuousOn
  let _ : IsFiniteMeasure π := hπ.1
  apply (integrable_const (L * C)).mono' hm.aestronglyMeasurable
  filter_upwards [coupling_ae_product hk.measurableSet he hπ] with z hz
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (hL _ hz.1) (hC z ⟨hz.1,subset_closure hz.2⟩) (norm_nonneg _) hL0)

/-- Test the comparison exactly twice, on the translates by u and -u.
The first of these couplings attains zero linear cost. Coercivity is not used. -/
theorem translate_balance_of_bounded_comparison (hg : ConvexOn ℝ univ g)
    (hk : Model.body K) (u : Model.X n)
    (hcmp : ∀ F, Bornology.IsBounded F → Model.finitePerimeter F → volume F = volume K →
      ∃ π, Model.coupling K F π ∧ Integrable (Model.linearCost g) π ∧
        0 ≤ (Model.perimeter F).toReal - (Model.perimeter K).toReal +
          ∫ z, Model.linearCost g z ∂π) :
    (∫ x in K, inner ℝ (gradient g x) u) = 0 ∧
      ∃ π, Model.coupling K ((fun x => x + u) '' K) π ∧
        Integrable (Model.linearCost g) π ∧ (∫ z, Model.linearCost g z ∂π) = 0 := by
  have hi : IntegrableOn g K :=
    hg.locallyLipschitz.continuous.continuousOn.integrableOn_compact hk.1
  have test (w : Model.X n) :
      ∃ π, Model.coupling K ((fun x => x + w) '' K) π ∧
        Integrable (Model.linearCost g) π ∧ 0 ≤ (∫ z, Model.linearCost g z ∂π) ∧
        (∫ z, Model.linearCost g z ∂π) ≤ ∫ x in K, inner ℝ (gradient g x) w := by
    have hc : IsCompact ((fun x => x + w) '' K) := hk.1.image (continuous_id.add continuous_const)
    have hf : Model.finitePerimeter ((fun x => x + w) '' K) :=
      ⟨hc.measurableSet, by rw [perimeter_translation]; exact body_perimeter_lt_top hk⟩
    obtain ⟨π,hπ,hl,h0⟩ := hcmp _ hc.isBounded hf (volume_translated hk.1.measurableSet w)
    rw [perimeter_translation, sub_self, zero_add] at h0
    exact ⟨π,hπ,hl,h0,linearCost_shift_le hg hπ hl hi w (convex_direction_integrable hg hk.1 w)
      (volume_restrict_translation hk.1.measurableSet w)⟩
  obtain ⟨π,hπ,hl,h0,hu⟩ := test u
  obtain ⟨_,_,_,h0',hu'⟩ := test (-u)
  have hneg := h0'.trans hu'
  simp only [inner_neg_right, integral_neg, neg_nonneg] at hneg
  exact ⟨le_antisymm hneg (h0.trans hu),π,hπ,hl,le_antisymm (hu.trans hneg) h0⟩

/-- For a general finite convex coercive potential the linear comparison on
bounded targets implies equality for every translate, up to an arbitrary null
modification. Comparison is applied only to the compact representatives. -/
theorem translate_equality_of_bounded_comparison (hg : Model.potential g)
    (hk : Model.body K) (ht : Model.translate K E)
    (hcmp : ∀ F, Bornology.IsBounded F → Model.finitePerimeter F → volume F = volume K →
      ∃ π, Model.coupling K F π ∧ Integrable (Model.linearCost g) π ∧
        0 ≤ (Model.perimeter F).toReal - (Model.perimeter K).toReal +
          ∫ z, Model.linearCost g z ∂π) :
    Model.energy g K + (Model.bregman g K E : EReal) = Model.energy g E := by
  obtain ⟨u,hu⟩ := ht
  rw [energy_congr_ae g hu, bregman_target_congr_ae g K hu]
  let T := (fun x => x + u) '' K
  have hc : IsCompact T := hk.1.image (continuous_id.add continuous_const)
  have hper : Model.perimeter T = Model.perimeter K := perimeter_translation K u
  have hf : Model.finitePerimeter K := ⟨hk.1.measurableSet, body_perimeter_lt_top hk⟩
  have hft : Model.finitePerimeter T := ⟨hc.measurableSet, by rw [hper]; exact hf.2⟩
  have hi : IntegrableOn g K :=
    hg.1.locallyLipschitz.continuous.continuousOn.integrableOn_compact hk.1
  have hj : IntegrableOn g T :=
    hg.1.locallyLipschitz.continuous.continuousOn.integrableOn_compact hc
  obtain ⟨hz,π,hπ,hl,he⟩ := translate_balance_of_bounded_comparison hg.1 hk u hcmp
  have h0 : 0 ≤ (Model.perimeter T).toReal - (Model.perimeter K).toReal +
      ∫ z, Model.linearCost g z ∂π := by rw [hper, sub_self, zero_add, he]
  apply le_antisymm (energy_of_linear_comparison hg.1 (potential_bddBelow hg) hf hft
    hk.1.measure_ne_top hc.measure_ne_top hi hj hπ hl h0).2.2.1
  let d := (∫ x in T, g x) - ∫ x in K, g x
  have hd : ENNReal.ofReal d ≤ Model.bregman g K T := by
    refine le_iInf fun ρ => le_iInf fun hρ => ?_
    have hlin := coupling_linear_integrable_convex hg.1 hk.1 hc.isBounded hc.measurableSet hρ
    obtain ⟨hbρ,hint⟩ := integral_bregmanCost hρ hi hj hlin
    have hρ0 := (linearCost_shift_le hg.1 hρ hlin hi u (convex_direction_integrable hg.1 hk.1 u)
      (volume_restrict_translation hk.1.measurableSet u)).trans_eq hz
    change ENNReal.ofReal d ≤ ∫⁻ z, ENNReal.ofReal (bregmanCost g z) ∂ρ
    rw [← ofReal_integral_eq_lintegral_ofReal hbρ (coupling_bregman_nonneg hg.1 hρ), hint]
    apply ENNReal.ofReal_le_ofReal
    unfold d
    linarith only [hρ0]
  have hd' : (d : EReal) ≤ (Model.bregman g K T : EReal) := by
    apply le_trans _ (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hd)
    rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal']
    exact EReal.coe_le_coe (le_max_left _ _)
  change Model.energy g T ≤ Model.energy g K + (Model.bregman g K T : EReal)
  apply le_trans _ (add_le_add le_rfl hd')
  rw [energy_eq_real_bounded hft hc.isBounded hg, energy_eq_real_bounded hf hk.1.isBounded hg,
    hper, ← EReal.coe_add]
  apply EReal.coe_le_coe
  unfold d
  linarith

end Crossing.Contact
end
