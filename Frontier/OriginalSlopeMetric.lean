import Frontier.SlopeJetLimit
import Frontier.CollarBounds
import Frontier.CollarLift

/-! The zero-scale preimage and metric bound are obtained on the
open source, with a Lipschitz estimate on the whole slope space. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K : Set (Model.X n)} {u T : Model.X n → Model.X n}
    {L : ℝ≥0} {r c : ℝ} {x : Model.X n}

theorem original_slope_tendsto {δ : ℕ → ℝ}
    (hn : 1 ≤ n) (hk : Model.body K) (hu : Supports (envelope K) u K)
    (hl : LipschitzOnWith L u K) (hx : x ∈ interior K) (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun j => slope (envelope K) u (δ j) x) atTop
      (𝓝 (slope (envelope K) u 0 x)) := by
  have hs := (interior_height_data hn hk hu hl).1 x hx
  have hd : Tendsto (fun j => height (envelope K) (δ j) x) atTop
      (𝓝 (height (envelope K) 0 x)) := (tendsto_const_nhds.add (ht.pow 2)).sqrt
  exact (hd.inv₀ hs.ne').smul (tendsto_const_nhds (x := x+u x))

theorem original_slope_pos (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hx : x ∈ interior K) (hdu : DifferentiableAt ℝ u x) (v : Model.X n) :
    let p := slope (envelope K) u 0
    ‖v‖^2 + inner ℝ (p x) v ^ 2 ≤
      height (envelope K) 0 x * inner ℝ v (fderiv ℝ p x v) := by
  intro p
  let δ := fun j : ℕ => 1 / ((j:ℝ)+1)
  have hd (j) : 0 < δ j := by unfold δ;positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨_,hp,hg,_⟩ := slope_differential_limit hn hk hu hl hd ht hx hdu
  have hs : Tendsto (fun j => height (envelope K) (δ j) x) atTop
      (𝓝 (height (envelope K) 0 x)) := (tendsto_const_nhds.add (ht.pow 2)).sqrt
  have hv : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
  have hcv : Continuous (fun A : Model.X n →L[ℝ] Model.X n => A v) :=
    continuous_id.clm_apply continuous_const
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add ((hp.inner hv).pow 2)) (hs.mul (hv.inner ((hcv.tendsto _).comp hg)))
    (Eventually.of_forall fun j => collar_slope_pos hk hu hl (hd j) hx hdu v)

theorem original_weighted_inverse (hn : 1 ≤ n) (hk : Model.body K)
    (hr : K ⊆ closedBall 0 r)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K) (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hi : ∀ y, T y ∈ interior K)
    (ht : Function.RightInverse T (slope (envelope K) u 0)) :
    LipschitzWith (collarExtensionScale n c r) (fun z => W z • T z) := by
  let δ := fun j : ℕ => 1 / ((j:ℝ)+1)
  have hd (j) : 0 < δ j := by unfold δ;positivity
  have hd' (j) : δ j ≤ 1 := by
    unfold δ
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let P := fun j y => slope (envelope K) u (δ j) (T y)
  have hp (y) : Tendsto (fun j => P j y) atTop (𝓝 y) := by
    have h := original_slope_tendsto hn hk hu hl (hi y) hδ
    rw [ht y] at h
    exact h
  have hw (y) := ((collar_W_lip n).continuous.tendsto _).comp (hp y)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  refine le_of_tendsto_of_tendsto
    (((hw x).smul (tendsto_const_nhds (x := T x))).dist
      ((hw y).smul (tendsto_const_nhds (x := T y))))
    (((hp x).dist (hp y)).const_mul _) (Eventually.of_forall fun j => ?_)
  obtain ⟨S,hS,he⟩ := collar_weighted_inverse hn hk hr hu hc hch (hd j) (hd' j)
  have h := hS.dist_le_mul (P j x) (P j y)
  unfold P at h
  rw [he _ (hi x),he _ (hi y)] at h
  exact h

end Crossing.Contact
end
