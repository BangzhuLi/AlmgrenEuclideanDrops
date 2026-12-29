module

public import Frontier.FiniteSkin
public import Frontier.MeanTest

@[expose] public section

/-! Conditional reduction of the Euler equation to a specified first
variation formula. The actual variation and the volume correction are
fixed here. No local regularity or a.e. convergence is an input. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

open MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal

def normalVariation (K : Set (Model.X n)) (φ : Model.X n → ℝ) (t : ℝ) :=
  convexHull ℝ ((fun x => x + (t * φ x) • gradient (signedSupport K) x) '' frontier K)

def restoredVariation (K : Set (Model.X n)) (v : ℝ) (φ : Model.X n → ℝ) (t : ℝ) :=
  let E := normalVariation K φ t
  ((v / volume.real E) ^ (n : ℝ)⁻¹) • E

/-- The outstanding analytic hypothesis. The positive multiplier accounts
for the normalization of the Hausdorff measure. The derivative is for
the volume-restored body, with the pressure term already subtracted. -/
def RestoredFirstVariation (K : Set (Model.X n)) (g : Model.X n → ℝ) (v c : ℝ) : Prop :=
  let μ := (hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K)
  ∃ a : ℝ, 0 < a ∧ ∀ φ : Model.X n → ℝ, Continuous φ → ConcaveOn ℝ univ φ →
    let E := restoredVariation K v φ
    (∀ᶠ t in 𝓝[>] (0:ℝ), Model.body (E t) ∧ volume (E t) = ENNReal.ofReal v ∧
      Model.energy g (E t) < ⊤) ∧
    Tendsto (fun t => ((Model.energy g (E t)).toReal - (Model.energy g K).toReal) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (a * ∫ x, (signedMean K x + g x - c) * φ x ∂μ))

theorem convex_min_prescribed_of_variation {g : Model.X n → ℝ} {v c : ℝ} (hn : 1 ≤ n)
    (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hvary : RestoredFirstVariation K g v c) :
    ∀ᵐ x ∂(hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K),
      signedMean K x + g x = c := by
  let μ : Measure (Model.X n) := (hausdorffMeasure ((n-1 : ℕ) : ℝ)).restrict (frontier K)
  obtain ⟨r,hr,h,_,_,_,ht⟩ := convex_min_regular hn hv hg hm
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (rolling_surface_finite hn hm.1 hr h).ne
  have hμ : ∀ᵐ x ∂μ, x ∈ frontier K := ae_restrict_mem isClosed_frontier.measurableSet
  refine prescribed_of_concave_tests hn hm.1 hr h hμ
    (continuousOn_univ.mp (hg.1.continuousOn isOpen_univ)) hg.1 ht ?_
  obtain ⟨a,ha,hφ⟩ := hvary
  intro φ hc hf
  obtain ⟨he,ht'⟩ := hφ φ hc hf
  have hb : Model.energy g K ≠ ⊥ := by
    rw [(convex_min_properties hn hv hg hm).2.2.2]
    exact EReal.coe_ne_bot _
  apply nonneg_of_mul_nonneg_right _ ha
  apply ge_of_tendsto ht'
  filter_upwards [he,self_mem_nhdsWithin] with t hE hpos
  have hm' := hm.2.2 _ hE.1 hE.2.1
  exact div_nonneg (sub_nonneg.mpr (EReal.toReal_le_toReal hm' hb hE.2.2.ne))
    (le_of_lt (show 0 < t from hpos))

end Crossing.Contact
end
