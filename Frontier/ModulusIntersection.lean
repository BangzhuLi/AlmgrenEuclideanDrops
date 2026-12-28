import Frontier.MeasurableDrops
import Frontier.FlatMinimizers

/-! The residual is centered at the source barycenter. Its pointwise
sublevel test on all of K is exactly the flat-segment constraint. -/
open Set MeasureTheory
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {g : Model.X n → ℝ} {v m : ℝ} {K : Set (Model.X n)}

theorem modulus_flat_intersection (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hk : Model.convexMin g v K)
    (hm : 0 ≤ m) (hc : ConvexOn ℝ univ (modulusResidual g m (Model.center K))) :
    let h := modulusResidual g m (Model.center K)
    flatTranslations h K = ⋂ x ∈ K, {a | h (x+a) ≤ h x} := by
  intro h
  have hvol : 0 < volume.real K := by
    rwa [Measure.real, hk.2.1, ENNReal.toReal_ofReal hv.le]
  ext a
  rw [mem_flatTranslations_iff_integral_min hc hk.1 hvol
    (modulusResidual_minimizes_integral hn hv hg hk hm hc)]
  simp only [mem_iInter,mem_ofPred_eq,h]

end Crossing.Contact
end
