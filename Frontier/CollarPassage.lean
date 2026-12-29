module

public import Frontier.CollarTest
public import Frontier.CollarJetLimit
public import Frontier.CollarAmplitude

@[expose] public section

/-! The zero-boundary-weight passage rule for the collar field. The
potential is smoothed inside a fixed smooth inverse, then the smoothing
of the scaled inverse is removed. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex
variable {n : ℕ} {K E : Set (Model.X n)} {u p T S V q : Model.X n → Model.X n}
  {φ Φ ψ β J g : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {B R L : ℝ≥0} {C M r b a δ c : ℝ} {x y z e : Model.X n}
  {D Q : Model.X n →L[ℝ] Model.X n}

theorem collar_pair_lip (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (hg : ContDiff ℝ 1 g) (hg₀ : ∀ w, ‖g w‖ ≤ 1) (hg₁ : ∀ w, ‖fderiv ℝ g w‖ ≤ 2)
    (ht : TransportConclusion volume K E p φ Φ ψ H U L R)
    (hd : TransportDefect K E p Φ ψ H U β J) (hS : LipschitzWith B S)
    {Y : ℕ → Model.X n → Model.X n} (hY : LipSmoothing S B Y)
    (hm : 0 ≤ M) (hamp : ∀ j z, ‖Y j z‖ ≤ M * W z) :
    CompensatedPair (volume.restrict E) (Model.perimeter E).toReal (collarTestScale B M) 2
      (fun y => inverseCost (gradient ψ y) (U y))
      (fun y => collarDensity g y (gradient ψ y) (S (gradient ψ y))
        (fderiv ℝ S (gradient ψ y)) (U y)) := by
  let : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact he.measure_lt_top⟩
  obtain ⟨u,hs⟩ := convex_gradient_sequence ht.backward.1 ht.backward.2
  let f := fun (Z : Model.X n → Model.X n) (y z : Model.X n)
    (Q : Model.X n →L[ℝ] Model.X n) => collarDensity g y z (Z z) (fderiv ℝ Z z) Q
  have h₁ j i := collar_test_pair he hf hg hg₀ hg₁ (hY.C1 j) (hY.lip j) hm (hamp j)
    (smooth_gradient_C1 (hs.1 i).1)
    (fun y => (smooth_gradient_psd (hs.1 i).1 (hs.1 i).2.1 y).1)
    (fun y v => by rw [real_inner_comm]; exact (smooth_gradient_psd
      (hs.1 i).1 (hs.1 i).2.1 y).2 v)
  have h₂ (j : ℕ) : CompensatedPair (volume.restrict E) (Model.perimeter E).toReal
      (collarTestScale B M) 2 (fun y => inverseCost (gradient ψ y) (U y))
      (fun y => f (Y j) y (gradient ψ y) (U y)) := by
    refine CompensatedPair.limit (h₁ j) hd.inverse_integrable ?_
    filter_upwards [ae_restrict_of_ae ht.inverse_hessian.2] with y hy
    obtain ⟨h₃,h₄⟩ := hs.2 y (U y) hy
    refine ⟨((inverseCost_continuous _).tendsto _).comp (h₃.prodMk_nhds h₄),?_⟩
    exact collarDensity_tendsto hg h₃ (((hY.C1 j).continuous.tendsto _).comp h₃)
      ((((hY.C1 j).continuous_fderiv one_ne_zero).tendsto _).comp h₃) h₄
  refine CompensatedPair.limit h₂ hd.inverse_integrable ?_
  filter_upwards [hY.target_ae ht hS] with y hy
  exact ⟨tendsto_const_nhds, collarDensity_tendsto hg tendsto_const_nhds
    (hY.pointwise _) hy.2.1 tendsto_const_nhds⟩

def collarPassageScale (n : ℕ) (c r a : ℝ) :=
  let B := collarExtensionScale n c r
  collarTestScale B (collarAmplitude B r a)

/-- The inverse is selected before choosing a scalar weight. A quadratic
support deficit is enough to make the constant uniform in δ ∈ (0,1]. -/
theorem collar_passage_of_chord (hn : 1 ≤ n) (hk : Model.body K)
    (hr : K ⊆ closedBall 0 r) (ha : 0 < a) (hi : closedBall x a ⊆ K)
    (hu : Supports (envelope K) u K)
    (hc : 0 < c)
    (hch : ∀ p w, Outer K p w → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ w (p-y))
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : Bornology.IsBounded E) (hf : Model.finitePerimeter E)
    (ht : TransportConclusion volume K E (slope (envelope K) u δ) φ Φ ψ H U L R)
    (hd : TransportDefect K E (slope (envelope K) u δ) Φ ψ H U β J) :
    let p := slope (envelope K) u δ
    ∃ S : Model.X n → Model.X n, LipschitzWith (collarExtensionScale n c r) S ∧
      (∀ x ∈ interior K, S (p x) = W (p x) • x) ∧
      ∀ g : Model.X n → ℝ, ContDiff ℝ 1 g → (∀ w, ‖g w‖ ≤ 1) →
        (∀ w, ‖fderiv ℝ g w‖ ≤ 2) →
        CompensatedPair (volume.restrict E) (Model.perimeter E).toReal
          (collarPassageScale n c r a) 2
          (fun y => inverseCost (gradient ψ y) (U y))
          (fun y => collarDensity g y (gradient ψ y) (S (gradient ψ y))
            (fderiv ℝ S (gradient ψ y)) (U y)) := by
  intro p
  obtain ⟨S,hS,hT⟩ := collar_weighted_inverse hn hk hr hu hc hch hδ hδ'
  obtain ⟨Y,hY⟩ := exists_lip_smoothing hS
  have hR : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp (hr (hi (mem_closedBall_self ha.le))))
  refine ⟨S,hS,hT,fun g hg hg₀ hg₁ => ?_⟩
  exact collar_pair_lip he hf hg hg₀ hg₁ ht hd hS hY
    (by unfold collarAmplitude; positivity)
    (collar_amplitude hk hr hu ha hi hS hT hY)

end Crossing.Contact
end
