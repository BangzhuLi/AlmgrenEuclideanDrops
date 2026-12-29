module

public import Frontier.SharpCoefficient
public import Frontier.FlatMinimizers
public import Frontier.GeneralDrops

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {g : Model.X n → ℝ} {K E : Set (Model.X n)} {m v : ℝ}

theorem squareCost_target_congr_ae {T : Set (Model.X n)}
    (he : E =ᵐ[volume] T) (K : Set (Model.X n)) :
    Model.squareCost K E = Model.squareCost K T := by
  unfold Model.squareCost Model.coupling
  simp only [Measure.restrict_congr_set he]

/-- Direct lower bound by integrating the supporting affine function
of the squared norm at the prescribed translation. -/
theorem translated_squareCost_lower (hk : IsCompact K) (a : Model.X n) :
    ENNReal.ofReal (volume.real K * ‖a‖^2) ≤
      Model.squareCost K ((fun x => x+a) '' K) := by
  let T := (fun x => x+a) '' K
  have ht : IsCompact T := hk.image (continuous_id.add continuous_const)
  unfold Model.squareCost
  refine le_iInf fun π => le_iInf fun hπ => ?_
  let _ : IsFiniteMeasure π := hπ.1
  have hmass : π.real univ = volume.real K := by
    have he : π univ = volume K := by
      simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using
        congrArg (fun μ : Measure (Model.X n) => μ univ) hπ.2.1
    exact congrArg ENNReal.toReal he
  let f := fun x : Model.X n => inner ℝ a x
  have hf : Continuous f := continuous_const.inner continuous_id
  have hi : IntegrableOn f K volume := hf.continuousOn.integrableOn_compact hk
  obtain ⟨hi₁,he₁⟩ := lift_marginal_integral measurable_fst hπ.2.1 hi
  obtain ⟨hi₂,he₂⟩ := lift_marginal_integral measurable_snd hπ.2.2
    (hf.continuousOn.integrableOn_compact ht)
  have he : MeasurableEmbedding (fun z => z+a) :=
    (MeasurableEquiv.addRight a).measurableEmbedding
  have ht' : (∫ x in T, f x) = (∫ x in K, f x) + volume.real K * ‖a‖^2 := by
    unfold T
    rw [(measurePreserving_add_right volume a).setIntegral_image_emb he]
    simp only [f, inner_add_right, real_inner_self_eq_norm_sq]
    let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
    rw [integral_add hi (integrable_const _), setIntegral_const, smul_eq_mul]
  let q := fun z : Model.X n × Model.X n => ‖z.2-z.1‖^2
  have hq : Integrable q π := by
    have hcont : Continuous q := by unfold q; fun_prop
    have hj : IntegrableOn q (K ×ˢ T) π :=
      hcont.continuousOn.integrableOn_compact (hk.prod ht)
    unfold IntegrableOn at hj
    rw [Measure.restrict_eq_self_of_ae_mem
      (coupling_ae_product hk.measurableSet ht.measurableSet hπ)] at hj
    exact hj
  change _ ≤ ∫⁻ z, ENNReal.ofReal (q z) ∂π
  rw [← ofReal_integral_eq_lintegral_ofReal hq
    (Eventually.of_forall fun z => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hsub : Integrable (fun z => f z.2 - f z.1) π := hi₂.sub hi₁
  calc
    _ = ∫ z, (2*(f z.2 - f z.1) - ‖a‖^2) ∂π := by
      rw [integral_sub (hsub.const_mul 2) (integrable_const _),
        integral_const_mul, integral_sub hi₂ hi₁, he₁, he₂.trans ht', integral_const,
        smul_eq_mul, hmass]
      ring
    _ ≤ _ := by
      refine integral_mono ((hsub.const_mul 2).sub (integrable_const _)) hq ?_
      intro z
      change 2*(inner ℝ a z.2 - inner ℝ a z.1) - ‖a‖^2 ≤ ‖z.2 - z.1‖^2
      have h := sq_nonneg ‖a - (z.2 - z.1)‖
      rw [norm_sub_sq_real, inner_sub_right] at h
      linarith only [h]

theorem squareCost_translate (hk : IsCompact K) (a : Model.X n) :
    Model.squareCost K ((fun x => x+a) '' K) =
      ENNReal.ofReal (volume.real K * ‖a‖^2) := by
  refine le_antisymm ?_ (translated_squareCost_lower hk a)
  let P := fun x : Model.X n => (x,x+a)
  have hp : Measurable P := by unfold P; fun_prop
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  have hπ : Model.coupling K ((fun x => x+a) '' K) ((volume.restrict K).map P) := by
    refine ⟨inferInstance,?_,?_⟩
    · exact (Measure.map_map measurable_fst hp).trans Measure.map_id
    · exact (Measure.map_map measurable_snd hp).trans (volume_restrict_translation hk.measurableSet a)
  unfold Model.squareCost
  refine (iInf₂_le _ hπ).trans ?_
  rw [lintegral_map (by fun_prop) hp]
  simp only [P, add_sub_cancel_left, lintegral_const, Measure.restrict_apply_univ,
    Measure.real, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hk.measure_lt_top.ne]
  exact le_of_eq (mul_comm _ _)

end Crossing.Contact
end
