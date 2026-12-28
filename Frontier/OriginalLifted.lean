import Frontier.LiftedDirectional
import Frontier.ChordBall
import Frontier.WeakMollLimit
import Frontier.InteriorSlope

/-! Physical distance is an input only on the source, through its
one-sided modulus. The slope extension is global. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n}
  {M r δ c : ℝ} {x y z e : Model.X n}

theorem original_lifted_supply (n : ℕ) :
  ∀ {K : Set (Model.X n)} {r R c : ℝ} {u : Model.X n → Model.X n} {L : ℝ≥0},
    1 ≤ n → Model.body K → 0 < r → InnerSpheres K r → 0 < R →
    K ⊆ closedBall (0 : Model.X n) R → 0 < c → QuadraticSupport K c →
    Supports (envelope K) u K → LipschitzOnWith L u K →
    ∀ (τ : Model.X n → ℝ) (t : Model.X n),
      (∀ x ∈ K, τ (x+t) ≤ 0) →
      (∀ x ∈ frontier K, τ (x+t) = 0) →
      (∀ x ∈ K, ∀ y ∈ K, τ (x+t) - τ (y+t) ≤ max 0 (signedSupport K x - signedSupport K y)) →
      let p := slope (envelope K) u 0
      let C := 8 * liftedScale (W (1/(2*c))) R r
      ∃ (L : ℝ≥0) (s : Model.X n → ℝ), LipschitzWith L s ∧
        (∀ x ∈ interior K, s (p x) = τ (x+t)) ∧
        (∀ q, |s q| ≤ C * reciprocalW q ^ 2) ∧
        (∀ᵐ q ∂volume, ∀ v, |fderiv ℝ s q v| ≤ C * (reciprocalW q)^2 *
          Real.sqrt (‖v‖^2 - inner ℝ (normal q) v ^2)) := by
  intro K r R c u L hn hk hr hi hR hK hc hch hu hL τ t inside zero mono p C
  let M := W (1/(2*c))
  let A := liftedScale M R r
  have hM : 0 < M := W_pos _
  have hA : 0 < A := liftedScale_pos hM hR.le
  let f := fun x => -τ (x+t)
  have h0 (x) (hx : x ∈ interior K) : 0 ≤ f x :=
    neg_nonneg.mpr (inside x (interior_subset hx))
  let P := fun d => slope (envelope K) u d
  have hconv (x) (hx : x ∈ interior K) : Tendsto (fun d => P d x) (𝓝[>] (0:ℝ)) (𝓝 (p x)) := by
    have hs := (interior_height_data hn hk hu hL).1 x hx
    have hδ : Tendsto (fun d : ℝ => d) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hsq : Tendsto (fun d => height (envelope K) d x) (𝓝[>] (0:ℝ))
        (𝓝 (height (envelope K) 0 x)) :=
      (tendsto_const_nhds.add (hδ.pow 2)).sqrt
    exact (hsq.inv₀ hs.ne').smul (tendsto_const_nhds (x := x+u x))
  have hcW : Continuous (reciprocalW : Model.X n → ℝ) :=
    (collar_W_lip n).continuous.inv₀ (fun q => (W_pos q).ne')
  have hu₁ : ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ), 0 < d ∧ d ≤ 1 :=
    by
      filter_upwards [eventually_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))] with d hd he
      exact ⟨hd,he⟩
  have hbound (x) (hx : x ∈ interior K) : ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ),
      height (envelope K) d x * W (P d x) ≤ M :=
    hu₁.mono fun _ hd => collar_scale hn hk hu hc hch hd.1 hd.2 hx
  have hf (x) (hx : x ∈ interior K) : f x ≤ A * reciprocalW (p x)^2 := by
    obtain ⟨e,he⟩ := signedSupport_max hn hk x
    have hh := outer_on_frontier (signedMax_outer hk he)
    have hb := mono _ (signedMax_outer hk he).1 _ (interior_subset hx)
    rw [zero _ hh,zero_sub,signedSupport_frontier hn hk hh,zero_sub,
      max_eq_right (neg_nonneg.mpr ((signedSupport_nonpos_iff hn hk).mpr (interior_subset hx)))] at hb
    refine hb.trans (ge_of_tendsto (tendsto_const_nhds.mul
      (((hcW.tendsto _).comp (hconv x hx)).pow 2)) ?_)
    filter_upwards [hu₁,hbound x hx] with d hd hdx
    exact (lifted_depth hn hk hu hd.1 (interior_subset hx) hK hdx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hl (x) (hx : x ∈ interior K) (y) (hy : y ∈ interior K) :
      f x - f y ≤ A * reciprocalW (p x) * liftedDist (p x) (p y) := by
    unfold f
    rw [neg_sub_neg]
    refine (mono _ (interior_subset hy) _ (interior_subset hx)).trans (max_le ?_ ?_)
    · exact mul_nonneg (mul_nonneg hA.le (reciprocalW_pos _).le) (liftedDist_nonneg _ _)
    · have hpx := hconv x hx
      have hpy := hconv y hy
      have hw := (hcW.tendsto _).comp hpx
      have hw' := (hcW.tendsto _).comp hpy
      have hz := (normal_C1.continuous.tendsto _).comp hpx
      have hz' := (normal_C1.continuous.tendsto _).comp hpy
      have hD : Tendsto (fun d => liftedDist (P d x) (P d y)) (𝓝[>] (0:ℝ))
          (𝓝 (liftedDist (p x) (p y))) :=
        (hz.sub hz').norm.add (hw.sub hw').abs
      refine ge_of_tendsto ((tendsto_const_nhds.mul hw).mul hD) ?_
      filter_upwards [hu₁,hbound x hx,hbound y hy] with d hd hdx hdy
      exact lifted_weight hn hk hu hd.1 (interior_subset hx) (interior_subset hy)
        hr hi hM hR.le hK hdx hdy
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
