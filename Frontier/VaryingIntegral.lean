import Frontier.HausdorffVolume
import Frontier.EnergyBridge
import Frontier.BodyPerimeter

/-! Paper I §6. Integration of varying potentials over moving bodies.
Only local uniform convergence on the containing ball is needed. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {S : ℕ → Set (Model.X n)} {K : Set (Model.X n)}
  {g : Model.X n → ℝ} {f : ℕ → Model.X n → ℝ} {R : ℝ}

/-- A local uniform limit on a common ball is enough, with no control
of the potentials outside it. The domains need only stabilize a.e. -/
theorem varying_integral_of_membership (hg : Continuous g) (hf : ∀ j, Continuous (f j))
    (hu : TendstoUniformlyOn f g atTop (closedBall 0 R))
    (hs : ∀ j, MeasurableSet (S j)) (hk : MeasurableSet K)
    (hsub : ∀ j, S j ⊆ closedBall 0 R) (hK : K ⊆ closedBall 0 R)
    (ha : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ S j ↔ x ∈ K) :
    Tendsto (fun j => ∫ x in S j, f j x) atTop (𝓝 (∫ x in K, g x)) := by
  let D := closedBall (0 : Model.X n) R
  have hD : IsCompact D := isCompact_closedBall _ _
  have hi : IntegrableOn (fun x => ‖g x‖ + 1) D volume :=
    (hg.norm.add continuous_const).continuousOn.integrableOn_compact hD
  have ht : Tendsto (fun j => ∫ x, (S j).indicator (f j) x ∂volume) atTop
      (𝓝 (∫ x, K.indicator g x ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (D.indicator (fun x => ‖g x‖ + 1)) ?_ ?_ (hi.integrable_indicator hD.measurableSet) ?_
    · exact Eventually.of_forall fun j =>
        ((hf j).measurable.indicator (hs j)).aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with j hj
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx]
        refine (norm_indicator_le_norm_self _ _).trans ?_
        have hd : dist (f j x) (g x) < 1 := by
          rw [dist_comm]
          exact hj x hx
        have h := dist_triangle (f j x) (g x) 0
        rw [dist_zero_right, dist_zero_right] at h
        linarith only [hd, h]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt (@hsub j x) hx), norm_zero]
    · filter_upwards [ha] with x hx
      by_cases h : x ∈ K
      · rw [indicator_of_mem h]
        refine (hu.tendsto_at (hK h)).congr' ?_
        filter_upwards [hx] with j hj
        exact (indicator_of_mem (hj.mpr h) _).symm
      · rw [indicator_of_notMem h]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx] with j hj
        exact (indicator_of_notMem (mt hj.mp h) _).symm
  simpa only [integral_indicator (hs _), integral_indicator hk] using ht

/-- Convergence on fixed convex competitors in real coordinates. -/
theorem varying_body_real_energy (hg : Model.potential g) (hf : ∀ j, Model.potential (f j))
    (hu : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R)) (hk : Model.body K) :
    Tendsto (fun j => (Model.perimeter K).toReal + ∫ x in K, f j x) atTop
      (𝓝 ((Model.perimeter K).toReal + ∫ x in K, g x)) := by
  obtain ⟨R,hR⟩ := hk.1.isBounded.subset_closedBall (0 : Model.X n)
  apply Tendsto.const_add
  exact varying_integral_of_membership (S := fun _ => K) hg.1.locallyLipschitz.continuous
    (fun j => (hf j).1.locallyLipschitz.continuous) (hu R) (fun _ => hk.1.measurableSet)
    hk.1.measurableSet (fun _ => hR) hR (Eventually.of_forall fun _ => Eventually.of_forall fun _ => Iff.rfl)

/-- The finite real expression for the model energy holds on all bodies. -/
theorem varying_body_energy_eq (hg : Model.potential g) (hk : Model.body K) :
    Model.energy g K = (((Model.perimeter K).toReal + ∫ x in K, g x : ℝ) : EReal) :=
  energy_eq_real_bounded ⟨hk.1.measurableSet, body_perimeter_lt_top hk⟩ hk.1.isBounded hg

theorem varying_body_energy (hg : Model.potential g) (hf : ∀ j, Model.potential (f j))
    (hu : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R)) (hk : Model.body K) :
    Tendsto (fun j => Model.energy (f j) K) atTop (𝓝 (Model.energy g K)) := by
  rw [varying_body_energy_eq hg hk]
  apply (EReal.tendsto_coe.mpr (varying_body_real_energy hg hf hu hk)).congr'
  exact Eventually.of_forall fun j => (varying_body_energy_eq (hf j) hk).symm

end Crossing.Contact
end
