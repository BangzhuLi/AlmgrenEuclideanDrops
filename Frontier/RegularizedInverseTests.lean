import Frontier.FiniteSurfaceLoss
import Frontier.InverseCostBonus
import Frontier.CompactAgreement
import Frontier.PotentialMollPair
import Frontier.PotentialMollCompact
import Frontier.TubeMoll

/-! Paper I, the smooth shortfall identity after Lemma 4.2. All terms
are evaluated for one sequence of smoothings of the original potential.
No equality between the nonsmooth shortfall and a limit is used. -/
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian Crossing.Cycles
variable {n : ℕ} {K E : Set (Model.X n)} {φ : Model.X n → ℝ}
  {H U A : Model.X n → Model.X n →L[ℝ] Model.X n} {p : Model.X n → Model.X n}
  {m : Measure (Model.X n)}

open scoped ContDiff

def RegularizedInverseTests (E Ω : Set (Model.X n)) (φ : Model.X n → ℝ)
    (U : Model.X n → Model.X n →L[ℝ] Model.X n) : Prop :=
  ∃ (k : Model.X n → ℝ) (L : ℕ → ℝ≥0) (Φ : ℕ → Model.X n → ℝ),
    ContDiff ℝ ∞ k ∧ (∀ z, k (-z) = k z) ∧ Function.support k ⊆ ball 0 1 ∧
    (∀ z, 0 ≤ k z) ∧ (∫ z, k z = 1) ∧
    (∀ i, LipschitzWith (L i) (Φ i)) ∧ (∀ i, ConvexOn ℝ univ (Φ i)) ∧
    (∀ K, IsCompact K → K ⊆ Ω → ∀ᶠ i in atTop, EqOn (dualValue φ) (Φ i) K) ∧
    let q := fun i : ℕ => gradient (potentialMoll volume k (Φ i) (1 / ((i : ℝ) + 1)))
    let h := fun i y => inverseCost (q i y) (fderiv ℝ (q i) y)
    (∀ᵐ y ∂volume.restrict E,
      Tendsto (fun i => q i y) atTop (𝓝 (gradient (dualValue φ) y)) ∧
      Tendsto (fun i => fderiv ℝ (q i) y) atTop (𝓝 (U y)) ∧
      Tendsto (fun i => h i y) atTop (𝓝 (inverseCost (gradient (dualValue φ) y) (U y)))) ∧
    ∀ i, ContDiff ℝ 1 (q i) ∧ (∀ y, 0 ≤ h i y) ∧ IntegrableOn (h i) E ∧
      Integrable (fun y => 1 - inner ℝ (outerNormal E y) (normal (q i y))) (reducedSurface E) ∧
      (∀ᵐ y ∂reducedSurface E, 0 ≤ 1 - inner ℝ (outerNormal E y) (normal (q i y))) ∧
      0 ≤ (Model.perimeter E).toReal - (∫ y in E, h i y) ∧
      (Model.perimeter E).toReal - (∫ y in E, h i y) =
        ∫ y, 1 - inner ℝ (outerNormal E y) (normal (q i y)) ∂reducedSurface E

theorem ZeroScalePair.regularized_inverse_tests (h : ZeroScalePair K E p φ H U)
    (hn : 1 ≤ n) (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤) :
    RegularizedInverseTests E (interior (convexHull ℝ (volume.restrict E).support)) φ U := by
  obtain ⟨k,hk,hs,hp,hm,hev⟩ :=
    exists_even_smooth_unit_kernel (volume : Measure (Model.X n))
  have hk₂ : ContDiff ℝ 2 k := hk.of_le (by norm_num)
  obtain ⟨L,Φ,hl,hc,ha⟩ := compact_convex_agreement isOpen_interior h.support_hull.2.2
  let r := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  have hrt : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hr⟩
  refine ⟨k,L,Φ,hk,hev,hs,hp,hm,hl,hc,ha,?_⟩
  intro q b
  constructor
  · filter_upwards [h.potentialMoll_test_limits
      (fun _ hy => compact_agreement_germ isOpen_interior ha hy) hl hc hk₂ hs hp hm hrt] with y hy
    exact ⟨hy.1,hy.2.1,hy.2.2.1⟩
  intro i
  have hu := smooth_potential_moll (hl i) (hc i) hk₂ hs hp hm (hr i)
  have hq : ContDiff ℝ 1 (q i) := smooth_gradient_C1 hu.1
  have hb (y) : 0 ≤ b i y := by
    obtain ⟨ht,hp'⟩ := smooth_gradient_psd hu.1 hu.2.1 y
    exact (nonneg_trace_and_cost ht (fun z => by rw [real_inner_comm]; exact hp' z) _).2
  obtain ⟨hi,hj,hp₀,heq⟩ :=
    smooth_inverse_surface_loss hn he hv hq (Eventually.of_forall hb)
  refine ⟨hq,hb,hi,hj,hp₀,?_,heq⟩
  exact le_trans (integral_nonneg_of_ae hp₀) heq.ge

end Crossing.Contact
end
