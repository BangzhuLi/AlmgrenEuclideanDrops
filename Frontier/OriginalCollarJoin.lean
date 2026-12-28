import Frontier.SmoothInverse
import Frontier.OriginalCollarDivergence
import Frontier.OriginalPerimeterBound
import Frontier.OriginalCoreFamily
import Frontier.OriginalWeighted

/-! Recover the uniform collar test by mollifying the original inverse.
The smoothing is produced from its Lipschitz estimate. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

namespace OriginalNearby
variable {n : ℕ} {K : Set (Model.X n)} {v c M η : ℝ}
  {a r τ b : ℝ} {x t : Model.X n} {T : Model.X n → Model.X n} {V : Set (Model.X n)}

def stripBound (a M : ℝ) := |M|+(a/2)⁻¹

def testFactor (n : ℕ) (r a c M : ℝ) :=
  let L := collarExtensionScale n c r
  originalTestFactor L (r+L) (stripBound a M) c

theorem transport (h : OriginalNearby K v c M η) (hn : 1 ≤ n) (hc : 0 < c) :
    ∃ T, OriginalTransport h.S h.E (slope (envelope h.S) h.u 0) T h.φ h.H h.U :=
  h.pair.original hn h.stationary.1 h.supports h.lip
    (strict_of_support_gap h.stationary.1.1.isClosed h.stationary.1.2.1 h.stationary.1.2.2 hc h.chord)

theorem collar_for_core (h : OriginalNearby K v c M η)
    (hn : 1 ≤ n) (hk : Model.body K)
    (hc : 0 < c) (ha : 0 < a) (hi : closedBall x a ⊆ h.S)
    (hr : h.S ⊆ closedBall 0 r)
    (ht : OriginalTransport h.S h.E (slope (envelope h.S) h.u 0) T h.φ h.H h.U)
    (hη : η ≤ τ) (hτ : 0 < τ) (hw : τ ≤ collarWidth c a (stripBound a M))
    (hV : IsOpen V)
    (hcore : OriginalCoreData h.S h.E h.forward (T ∘ gradient (dualValue h.φ))
      t {z | signedSupport K z ≤ -τ} V b h.d) :
    HasAlignedCollarData h.S h.forward h.d (W (1/(2*c)))⁻¹ (4*stripBound a M)
      (testFactor n r a c M) b := by
  let L := collarExtensionScale n c r
  let S := fun z => W z • T z
  let p := slope (envelope h.S) h.u 0
  have hr₀ := (norm_nonneg x).trans (mem_closedBall_zero_iff.mp (hr (hi (mem_closedBall_self ha.le))))
  have hC : 0 ≤ stripBound a M := by unfold stripBound;positivity
  have hs : LipschitzWith L S := original_weighted_inverse hn h.stationary.1 hr
    h.supports h.lip hc h.chord ht.inverse_range ht.inverse_right
  have hT (z) (hz : z ∈ interior h.S) : S (p z) = W (p z) • z := by
    unfold S
    rw [show T (p z) = z from ht.inverse_left hz]
  have hm : OriginalSmoothing S L (r+L) := by
    obtain ⟨Y,hY⟩ := exists_lip_smoothing hs
    refine ⟨Y,hY.C1,hY.lip,?_,?_⟩
    · intro j z
      have hB : ‖Y j z-S z‖ ≤ (L:ℝ) := by
        rw [← dist_eq_norm]
        exact (hY.error j z).trans (div_le_self L.coe_nonneg (by simp))
      have hs₀ : ‖S z‖ ≤ W z * r := by
        unfold S
        rw [norm_smul,Real.norm_of_nonneg (W_pos z).le]
        exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp
          (hr (interior_subset (ht.inverse_range z)))) (W_pos z).le
      have he := norm_sub_le (Y j z-S z) (-S z)
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at he
      linarith only [he,hs₀,hB,le_mul_of_one_le_right L.coe_nonneg (collar_W_one z)]
    · filter_upwards [hs.ae_differentiableAt (μ := volume)] with z hz
      exact ⟨hY.pointwise z,hY.deriv z hz⟩
  have htr := original_stationary_trace hn h.stationary h.convex h.bound h.supports h.lip ha hi
  have htst := original_weighted_of_smoothing hn h.stationary.1 h.supports h.lip hc h.chord
    h.pair (h.defect hn) htr hs hT h.target.2.1 (h.target.2.2.trans_ne ENNReal.ofReal_ne_top)
    (add_nonneg hr₀ L.coe_nonneg) hm hC (show inverseLoss h.E (dualValue h.φ) h.U +
      (∫ z in h.S, h.J z) = h.d from rfl)
  obtain ⟨hbd,hpos⟩ := original_collar_divergence hn hk h.stationary.1 h.supports h.lip
    hc h.chord htr ha hi hC (fun _ hz => le_trans (h.upper hz) hη) hw hτ
  exact OriginalCoreData.to_collar hn h.stationary.1 h.target.2.1.1 h.supports h.lip ht
    hV.measurableSet hcore (collar_trace_measurable p).aestronglyMeasurable hbd hpos htst

end OriginalNearby
end Crossing.Contact
end
