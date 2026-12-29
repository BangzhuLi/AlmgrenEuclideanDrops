module

public import Frontier.LiftedDirectional
public import Frontier.ChordBall
public import Frontier.WeakMollLimit

@[expose] public section

/-! Physical distance is an input only on the source, through its
one-sided modulus. The slope extension is global. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

theorem lifted_supply (n : ℕ) :
  ∀ {K : Set (Model.X n)} {r R c : ℝ} {u : Model.X n → Model.X n} {δ : ℝ},
    1 ≤ n → Model.body K → 0 < r → InnerSpheres K r → 0 < R →
    K ⊆ closedBall (0 : Model.X n) R → 0 < c → QuadraticSupport K c →
    Supports (envelope K) u K → 0 < δ → δ ≤ 1 →
    ∀ (τ : Model.X n → ℝ) (t : Model.X n),
      (∀ x ∈ K, τ (x+t) ≤ 0) →
      (∀ x ∈ frontier K, τ (x+t) = 0) →
      (∀ x ∈ K, ∀ y ∈ K, τ (x+t) - τ (y+t) ≤ max 0 (signedSupport K x - signedSupport K y)) →
      let p := slope (envelope K) u δ
      let C := 8 * liftedScale (W (1/(2*c))) R r
      ∃ (L : ℝ≥0) (s : Model.X n → ℝ), LipschitzWith L s ∧
        (∀ x ∈ interior K, s (p x) = τ (x+t)) ∧
        (∀ q, |s q| ≤ C * reciprocalW q ^ 2) ∧
        (∀ᵐ q ∂volume, ∀ v, |fderiv ℝ s q v| ≤ C * (reciprocalW q)^2 *
          Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2)) := by
  intro K r R c u δ hn hk hr hi hR hK hc hch hu hδ hδ' τ t inside zero mono p C
  let M := W (1/(2*c))
  let A := liftedScale M R r
  have hM : 0 < M := W_pos _
  have hA : 0 < A := liftedScale_pos hM hR.le
  let f := fun x => -τ (x+t)
  have h0 (x) (hx : x ∈ interior K) : 0 ≤ f x :=
    neg_nonneg.mpr (inside x (interior_subset hx))
  have hbound (x) (hx : x ∈ interior K) : height (envelope K) δ x * W (p x) ≤ M :=
    collar_scale hn hk hu hc hch hδ hδ' hx
  have hf (x) (hx : x ∈ interior K) : f x ≤ A * reciprocalW (p x)^2 := by
    obtain ⟨e,he⟩ := signedSupport_max hn hk x
    have hh := outer_on_frontier (signedMax_outer hk he)
    have hb := mono _ (signedMax_outer hk he).1 _ (interior_subset hx)
    rw [zero _ hh,zero_sub,signedSupport_frontier hn hk hh,zero_sub,
      max_eq_right (neg_nonneg.mpr ((signedSupport_nonpos_iff hn hk).mpr (interior_subset hx)))] at hb
    exact hb.trans ((lifted_depth hn hk hu hδ (interior_subset hx) hK (hbound x hx)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  have hl (x) (hx : x ∈ interior K) (y) (hy : y ∈ interior K) :
      f x - f y ≤ A * reciprocalW (p x) * liftedDist (p x) (p y) := by
    unfold f
    rw [neg_sub_neg]
    refine (mono _ (interior_subset hy) _ (interior_subset hx)).trans (max_le ?_ ?_)
    · exact mul_nonneg (mul_nonneg hA.le (reciprocalW_pos _).le) (liftedDist_nonneg _ _)
    · exact lifted_weight hn hk hu hδ (interior_subset hx) (interior_subset hy)
        hr hi hM hR.le hK (hbound x hx) (hbound y hy)
  obtain ⟨F,hF,hb,hcone⟩ := exists_lifted_extension hA.le h0 hf hl
  have hLip := lifted_extension_lip hA.le hcone
  refine ⟨_, -F,hLip.neg,?_,?_,?_⟩
  · intro x hx
    rw [Pi.neg_apply,hF x hx]
    exact neg_neg _
  · intro q
    rw [Pi.neg_apply,abs_neg,abs_of_nonneg (hb q).1]
    have hAC : A ≤ 8*A := by linarith only [hA]
    exact (hb q).2.trans (mul_le_mul_of_nonneg_right hAC (sq_nonneg _))
  · filter_upwards [hLip.ae_differentiableAt (μ := volume)] with q hq
    intro v
    rw [fderiv_neg,neg_apply,abs_neg]
    exact lifted_directional hA.le hcone hq v

end Crossing.Contact
end
