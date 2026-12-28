import Frontier.LayerSourceShift
import Frontier.GapRigidity
import Frontier.MeasurableDrops
import Frontier.InteriorSlope

/-! Source-translation invariance of the gap for two minimizing bodies.
Flatness gives equality of gradients in the interior. This holds for
every second marginal, regardless of the target potential integral. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E J : Set (Model.X n)} {g : Model.X n → ℝ} {v : ℝ}
  {a x : Model.X n} {π : Measure (Model.X n × Model.X n)}

theorem flat_gradient_add (ha : a ∈ flatTranslations g K) (hx : x ∈ interior K) :
    gradient g (x+a) = gradient g x := by
  have he : (fun y => g (y+a)) =ᶠ[𝓝 x] g := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    simpa only [one_smul] using ha y hy 1 ⟨zero_le_one,le_rfl⟩
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at hd
  unfold gradient
  rw [hd]

theorem flat_correlation_integral (hk : Model.body K) (ha : a ∈ flatTranslations g K)
    (hπ : Model.coupling K E π) :
    (∫ z, inner ℝ (gradient g z.1) z.2 ∂π.map (layerSourceShift a)) =
      ∫ z, inner ℝ (gradient g z.1) z.2 ∂π := by
  have hi : ∀ᵐ x ∂π.map Prod.fst, x ∈ interior K := by
    rw [hπ.2.1,← interior_body_volume_eq hk]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hm : Measurable (fun z : Model.X n × Model.X n => inner ℝ (gradient g z.1) z.2) :=
    (show Continuous (fun z : Model.X n × Model.X n => inner ℝ z.1 z.2)
      from continuous_fst.inner continuous_snd).measurable.comp
        (((Crossing.Alex.gradient_measurable g).comp measurable_fst).prodMk measurable_snd)
  rw [integral_map (measurable_layerSourceShift a).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hi] with z hz
  exact congrArg (fun q => inner ℝ q z.2) (flat_gradient_add ha hz)

theorem flat_correlation_add (hk : Model.body K) (ha : a ∈ flatTranslations g K)
    (E : Set (Model.X n)) :
    Model.correlation g ((fun x => x+a) '' K) E = Model.correlation g K E := by
  unfold Model.correlation
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨ρ,hρ,rfl⟩
    let σ := ρ.map (layerSourceShift (-a))
    have hs : Model.coupling K E σ := by
      have h := layerSourceShift_coupling (K := (fun x => x+a) '' K)
        (hk.1.image (continuous_id.add continuous_const)).measurableSet hρ (-a)
      simpa only [image_image,add_neg_cancel_right,image_id'] using h
    refine ⟨σ,hs,?_⟩
    have hu : σ.map (layerSourceShift a) = ρ := by
      dsimp only [σ]
      rw [Measure.map_map (measurable_layerSourceShift _) (measurable_layerSourceShift _)]
      have hr : layerSourceShift a ∘ layerSourceShift (-a) = id := by
        funext z
        simp [layerSourceShift]
      rw [hr,Measure.map_id]
    have h := flat_correlation_integral hk ha hs
    rwa [hu] at h
  rintro ⟨σ,hσ,rfl⟩
  exact ⟨_,layerSourceShift_coupling hk.1.measurableSet hσ a,
    (flat_correlation_integral hk ha hσ).symm⟩

/-- Reduce the self-correlation correction to the existing zero-gap theorem
at a translate. This avoids integrating the gradient against a constant. -/
theorem minimizing_body_gap_add (hn : 2 ≤ n) (hg : Model.potential g)
    (hk : Model.body K) (hm : Model.minimizer g v K)
    (hm' : Model.minimizer g v ((fun x => x+a) '' K)) (E : Set (Model.X n)) :
    Model.gap g ((fun x => x+a) '' K) E = Model.gap g K E := by
  have ha : a ∈ flatTranslations g K :=
    (minimizing_translate_iff_flat hg hk hm hm'.1 (a := a) EventuallyEq.rfl).mp hm'
  have hc : IsCompact ((fun x => x+a) '' K) := hk.1.image (continuous_id.add continuous_const)
  have hi : IntegrableOn id ((fun x => x+a) '' K) :=
    continuous_id.continuousOn.integrableOn_compact hc
  have hz := (gap_zero_iff_translate hn hm.1.1 hg
    (convexMin_of_body_minimizer hk hm) hm'.1 hi).mpr ⟨a,EventuallyEq.rfl⟩
  unfold Model.gap at hz ⊢
  rw [perimeter_translation] at hz
  simp only [perimeter_translation,flat_correlation_add hk ha]
  linarith only [hz]

end Crossing.Contact
end
