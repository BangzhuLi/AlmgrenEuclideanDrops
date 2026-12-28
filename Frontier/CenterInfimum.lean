import Frontier.AsymTransfer
import Frontier.GapIdentity

/-! Pass from all offsets to their infimum without choosing a best translation. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
    {A c : ℝ}

theorem center_rate_of_offsets (hA : 0 < A) (hc : 0 < c)
    (hs : c * (Model.asymmetry K E)^2 ≤ Model.gap g K E)
    (h : ∀ t : Model.X n, Model.centeredCost K E ≤ ENNReal.ofReal
      (A * (Model.gap g K E + volume.real (symmDiff E ((fun x => x+t) '' K))))) :
    Model.centeredCost K E ≤ ENNReal.ofReal
      (A * (1 + (Real.sqrt c)⁻¹) * (Real.sqrt (Model.gap g K E) + Model.gap g K E)) := by
  let W := Model.centeredCost K E
  have hw : W ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h 0)
  have hg : 0 ≤ Model.gap g K E := (mul_nonneg hc.le (sq_nonneg _)).trans hs
  have ht : W.toReal / A - Model.gap g K E ≤ Model.asymmetry K E := by
    refine le_ciInf fun t => sub_le_iff_le_add.mpr ?_
    rw [add_comm,div_le_iff₀ hA,mul_comm]
    have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h t)
    rw [ENNReal.toReal_ofReal (mul_nonneg hA.le (add_nonneg hg measureReal_nonneg))] at hp
    exact hp
  have hsqrt : Model.asymmetry K E ≤ (Real.sqrt c)⁻¹ * Real.sqrt (Model.gap g K E) := by
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 hc)]
    have h' := Real.sqrt_le_sqrt hs
    rwa [Real.sqrt_mul hc.le, Real.sqrt_sq (asymmetry_nonneg K E)] at h'
  refine (ENNReal.ofReal_toReal hw).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := (div_le_iff₀ hA).mp (sub_le_iff_le_add.mp (ht.trans hsqrt))
  have h2 := mul_nonneg hA.le (Real.sqrt_nonneg (Model.gap g K E))
  have h3 := mul_nonneg (mul_nonneg hA.le (inv_nonneg.mpr (Real.sqrt_nonneg c))) hg
  linarith only [h1,h2,h3]

end Crossing.Contact
end
