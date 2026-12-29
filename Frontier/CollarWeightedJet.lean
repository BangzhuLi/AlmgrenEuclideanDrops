module

public import Frontier.CollarPairError

@[expose] public section

/-! Weighted pointwise error for the collar test. This retains the
square root of the weight on the square-root part of the deficit. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

open Crossing.MetricOT
variable {G : Model.X n →L[ℝ] Model.X n} {N A : Module.End ℝ (Model.X n)}
  {j t d : ℝ}

def collarErrorScale (C r a : ℝ) :=
  (4*C + 2*Real.sqrt (r*C)) * (2*Real.sqrt a + a)

theorem collar_relative_weight (hw : b ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hj : 0 ≤ j) :
    Real.sqrt b * relativeExcess (a*j) ≤
      (2*Real.sqrt a + a) * (Real.sqrt j * Real.sqrt b + j) := by
  have ht := Real.sqrt_le_sqrt hw.2
  rw [Real.sqrt_one] at ht
  rw [relativeExcess,Real.sqrt_mul ha]
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg ha hj),
    mul_nonneg (Real.sqrt_nonneg a) hj,
    mul_nonneg ha (mul_nonneg (Real.sqrt_nonneg j) (Real.sqrt_nonneg b))]

theorem collar_weighted_error
    (hsp : SpectralPair G.toLinearMap A Q.toLinearMap)
    (hex : InverseExcess G.toLinearMap A Q.toLinearMap b j)
    (hD : (collarInverseD z x D).toLinearMap * G.toLinearMap = 1)
    (hs : G.toLinearMap.IsSymmetric) (hu : ∀ v, 0 ≤ inner ℝ (G v) v)
    (hc : inverseCost z G ≤ C) (hr : 0 ≤ r)
    (hcoer : ∀ v, ‖v‖^2 ≤ r * inner ℝ (G v) v)
    (hb : 0 < b) (hj : 0 ≤ j) (ha : b⁻¹ ≤ a)
    (hg : ∀ w, g w ∈ Icc (0:ℝ) 1)
    (hg' : ∀ w, ‖fderiv ℝ g w‖ ≤ 2 * Real.sqrt (g w)) :
    let w := g (y - collarInverseValue z x)
    |w * collarTrace z G - collarDensity g y z x D Q| ≤
      collarErrorScale C r a * (Real.sqrt j * Real.sqrt w + j) := by
  intro w
  obtain ⟨ht,hm⟩ := collar_pair_error hsp hex hD hs hu hc hr hcoer hb hj ha
  have hC := (inverse_cost_positive hs hu).trans hc
  have ha' := (inv_pos.mpr hb).le.trans ha
  have hw : w ∈ Icc (0:ℝ) 1 := hg _
  have hw' : |w| ≤ Real.sqrt w := by
    rw [abs_of_nonneg hw.1]
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hw.1 hw.2)
  let Δ := collarField z - collarInverseD z x D (Q (collarField z))
  change |w * collarTrace z G - (w * collarTrace z Q +
    fderiv ℝ g (y - collarInverseValue z x) Δ)| ≤ _
  rw [← sub_sub,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_sub_comm,← Real.norm_eq_abs (fderiv ℝ g _ _)]
  refine (add_le_add (mul_le_mul hw' ht (abs_nonneg _) (Real.sqrt_nonneg _))
    (((fderiv ℝ g _).le_opNorm _).trans
      (mul_le_mul (hg' _) hm (norm_nonneg _) (by positivity)))).trans ?_
  refine le_trans (b := (4*C + 2*Real.sqrt (r*C)) * (Real.sqrt w *
    relativeExcess (a*j))) (le_of_eq ?_) ?_
  · dsimp only [w]
    ring
  rw [collarErrorScale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (collar_relative_weight hw ha' hj) (by positivity)

end Crossing.Contact
end
