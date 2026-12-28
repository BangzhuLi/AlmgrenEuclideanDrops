import Frontier.WeakWitness
import Frontier.WeakChart
import Frontier.WeakGeometry

/-! Application to the actual realized transport graph on a single
slope-controlled chart, translated into the coordinates of the median
argument. The bound on the inverse chart is purely geometric. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex

variable {n : ℕ} {K E : Set (Model.X n)} {u : Model.X n → Model.X n}
    {φ Φ ψ J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
    {C R L₀ : ℝ≥0} {r d δ ρ L c s : ℝ} {a : Model.X n}

theorem aligned_weakTest_on_graph (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hl : LipschitzOnWith L₀ u K) (hs : Supports (envelope K) u K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U C R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (hdef : inverseLoss E ψ U + (∫ x in K, J x) = d)
    (hρ : 0 < ρ) (hlow : LowerChartOn K (slope (envelope K) u δ) L ρ)
    (hs' : 0 < s) (hb : ∀ y ∈ ball a s, ‖gradient ψ y‖ ≤ L)
    (hc : 0 < c) (hmargin : ∀ z : Model.X n, ‖z‖ ≤ L → ‖normal z‖ + c ≤ 1) :
    ∃ T : Model.X n → Model.X n, LipschitzWith (extensionScale n r) T ∧
      LeftInvOn T (slope (envelope K) u δ) K ∧
      BoundaryInverse K E r d (fun y => T (gradient ψ y)-y)
        (fun y => J (T (gradient ψ y))) (fun y => inverseCost (gradient ψ y) (U y)) ψ ∧
      QuadraticWeakTest (ball (0 : Model.X n) (s/2))
        (((fun y => y+a) ⁻¹' E).indicator (fun y => y-T (gradient ψ (y+a))))
        (weakBoundaryCost n r s L c (n/ρ) (slopeFactor r L/ρ) * d) := by
  obtain ⟨T,hT,hinv,hD⟩ := boundary_inverse_on_graph hk hr he hf hl hs hδ hδ' ht hd hdef
  refine ⟨T,hT,hinv,hD,?_⟩
  let p := slope (envelope K) u δ
  let β := fun x => (height (envelope K) δ x * W (p x))⁻¹
  obtain ⟨_,_,_,_,_,_,_,_,_,hlip⟩ := coordinate_bounds hk.1 hδ (envelope_le hk.1) hs hl
  have hβ (x) (hx : x ∈ K) (hpx : ‖p x‖ ≤ L) : 0 < β x ∧ (β x)⁻¹ ≤ slopeFactor r L := by
    obtain ⟨hc',hW⟩ := envelope_weight_lower hk hr hδ hδ' hx hpx
    exact ⟨hc'.trans_le hW, by simpa only [slopeFactor,β,p,inv_inv] using inv_anti₀ hc' hW⟩
  have ha := envelope_slope_antilipschitz hk hr hs hδ hδ'
  have htrace := hd.chart_trace ht hk hlip.continuousOn hT hinv ha hρ hlow hβ
  let B := slopeFactor r L/ρ
  have hB : 0 ≤ B := by unfold B slopeFactor; positivity
  have htst := hD.quadraticWeakTest hf.1 hs' hb hc hmargin
    (A := (n:ℝ)/ρ) (B := B) (by positivity) (hD.weak.cost.const_mul B)
    (hD.weak.pos.mono (fun y hy => mul_nonneg hB hy))
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hD.weak.small hB)
    (U := ball a (s/2))
    (htrace.mono (fun y hy h => hy (hb y (ball_subset_ball (half_le_self hs'.le) h))))
    Subset.rfl
  have h := htst.align_inverse (X := fun y => T (gradient ψ y)) (fun y => by abel)
  have hball : ((fun y => y+a) ⁻¹' ball a (s/2)) = ball (0 : Model.X n) (s/2) := by
    ext y
    simp [mem_ball,dist_eq_norm]
  rw [hball] at h
  exact h

/-- No separate chart estimate or trace tail is required. -/
theorem aligned_weakTest_of_chord {x y : Model.X n}
    (hk : Model.body K) (hr : K ⊆ closedBall 0 r)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hl : LipschitzOnWith L₀ u K) (hs : Supports (envelope K) u K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U C R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U
      (fun x => (height (envelope K) δ x * W (slope (envelope K) u δ x))⁻¹) J)
    (hdef : inverseLoss E ψ U + (∫ x in K, J x) = d)
    (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y)
    (hs' : 0 < s) (hb : ∀ y ∈ ball a s, ‖gradient ψ y‖ ≤ L)
    (hc : 0 < c) (hmargin : ∀ z : Model.X n, ‖z‖ ≤ L → ‖normal z‖ + c ≤ 1) :
    let ρ := (((1 + L^2 + (L₀:ℝ)) * W L) / (dist x y/2))⁻¹
    ∃ T : Model.X n → Model.X n, LipschitzWith (extensionScale n r) T ∧
      LeftInvOn T (slope (envelope K) u δ) K ∧
      BoundaryInverse K E r d (fun y => T (gradient ψ y)-y)
        (fun y => J (T (gradient ψ y))) (fun y => inverseCost (gradient ψ y) (U y)) ψ ∧
      QuadraticWeakTest (ball (0 : Model.X n) (s/2))
        (((fun y => y+a) ⁻¹' E).indicator (fun y => y-T (gradient ψ (y+a))))
        (weakBoundaryCost n r s L c (n/ρ) (slopeFactor r L/ρ) * d) := by
  have hw := W_pos L
  have hdxy := dist_pos.mpr hne
  exact aligned_weakTest_on_graph hk hr he hf hl hs hδ hδ' ht hd hdef
    (by positivity) (lowerChartOn_of_chord hk hr hs hl hδ hδ' hx hy hne L)
    hs' hb hc hmargin


end Crossing.Contact
end
