module

public import Frontier.WeakInverse
public import Frontier.DisplacementAverage
public import Frontier.InteriorSlopes

@[expose] public section

/-! Local weak control on a fixed target. The radius and slope bound are
chosen before the transport index, and the error does not depend on the
shape or the derivative norm of the test. -/
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian

variable {n : ℕ} {E : Set (Model.X n)}
    {S : ℕ → Set (Model.X n)} {D : ℕ → Model.X n → Model.X n}
    {j h ψ : ℕ → Model.X n → ℝ} {r s : ℝ} {p : Model.X n} {d : ℕ → ℝ}

/-- The rescaled root majorant has vanishing integral. The constants
are independent of the two directions and of the pointwise test bound. -/
theorem WeakInverse.uniform_root_bound (he : Model.body E) (hd : Tendsto d atTop (𝓝 0))
    (hw : ∀ i, WeakInverse (S i) E r (d i) (D i) (j i) (h i) (ψ i)) (L : ℝ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ i (F : Model.X n → ℝ) (M : ℝ),
        (∀ᵐ y ∂volume.restrict E, |F y| ≤ M * rootControl (heightScale r)
          (slopeFactor r L * j i y) (W L ^ 3 * h i y)) →
        |∫ y in E, F y| ≤ M * ε i := by
  let _ : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact he.1.measure_lt_top⟩
  have hj : Tendsto (fun i => ∫ y in E, j i y) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun i => integral_nonneg_of_ae (hw i).pos) (fun i => (hw i).small)
  have ha : 0 ≤ slopeFactor r L := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hb : 0 ≤ W L ^ 3 := pow_nonneg (W_pos L).le _
  refine uniform_root_control (μ := volume.restrict E)
    (j := fun i y => slopeFactor r L * j i y) (h := fun i y => W L ^ 3 * h i y)
    (B := W L ^ 3 * (Model.perimeter E).toReal) (heightScale r).coe_nonneg
    (fun i => Integrable.const_mul (hw i).cost _) (fun i => Integrable.const_mul (hw i).trace _)
    (fun i => (hw i).pos.mono fun _ hy => mul_nonneg ha hy)
    (fun i => (hw i).hpos.mono fun _ hy => mul_nonneg hb hy) ?_ ?_
  · intro i
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hw i).bound hb
  · simpa only [integral_const_mul, mul_zero] using hj.const_mul (slopeFactor r L)

/-- Every interior point of the support hull has a common slope neighbourhood for
all inverse potentials, even if their global Lipschitz constants vary. -/
private theorem weak_inverse_slope_ball (he : Model.body E) (hn : 2 ≤ n)
    {a : Model.X n} (ha : a ∈ interior (convexHull ℝ (volume.restrict E).support))
    (hs : 0 < s) (hS : ∀ i, Model.body (S i) ∧ closedBall p s ⊆ S i ∧ S i ⊆ closedBall 0 r)
    (hw : ∀ i, WeakInverse (S i) E r (d i) (D i) (j i) (h i) (ψ i)) :
    ∃ b L : ℝ, 0 < b ∧ ∀ i, ∀ z ∈ ball a b, ‖gradient (ψ i) z‖ ≤ L := by
  obtain ⟨b,T,L,hb,_,hL,hslope⟩ := interior_slopes_of_push hn he.1.measurableSet ha r hs
  refine ⟨b,L,hb,?_⟩
  intro i z hz
  obtain ⟨_,_,u,δ,hu,hl,hδ,hc,hψ,hpush⟩ := (hw i).slopes
  exact gradient_norm_of_subgradient_bound hc hL.le
    (hslope E (S i) p u δ (ψ i) inter_subset_left (hS i).1 (hS i).2.1 (hS i).2.2
      hu hl hδ hc hψ hpush z hz)

/-- From the inverse cost and moving-metric bounds to local weak
displacement control, simultaneously for every admissible scalar test. -/
theorem localWeakDisplacement_of_weakInverse (he : Model.body E) (hn : 2 ≤ n)
    (hy : ∀ y ∈ interior E, y ∈ interior (convexHull ℝ (volume.restrict E).support))
    (hs : 0 < s) (hd : Tendsto d atTop (𝓝 0))
    (hS : ∀ i, Model.body (S i) ∧ closedBall p s ⊆ S i ∧ S i ⊆ closedBall 0 r)
    (hw : ∀ i, WeakInverse (S i) E r (d i) (D i) (j i) (h i) (ψ i)) :
    LocalWeakDisplacement E D := by
  intro a ha
  obtain ⟨b,L,hb,hgrad⟩ := weak_inverse_slope_ball he hn (hy a ha) hs hS hw
  obtain ⟨t,ht,hE⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ha)
  obtain ⟨ε,hε,herr⟩ := WeakInverse.uniform_root_bound he hd hw L
  refine ⟨min (b / 2) t, lt_min (half_pos hb) ht, ?_⟩
  intro M hM
  let C := M * (extensionScale n r : ℝ) * W L ^ 3
  refine ⟨fun i => C * d i + M * ε i, ?_, ?_⟩
  · simpa only [mul_zero, add_zero] using (hd.const_mul C).add (hε.const_mul M)
  intro i f hf hsub hsup v w hv hw'
  have hf₁ := hsub.trans (ball_subset_ball (min_le_left _ _))
  have hf₂ := hsub.trans ((ball_subset_ball (min_le_right _ _)).trans hE)
  obtain ⟨F,hF,hD⟩ := (hw i).test a b L hb (hgrad i) f hf hf₁ hf₂ M hM.le hsup v w hv hw'
  have hI := herr i F M hF
  have hadd (A B : ℝ) : |A| ≤ |A+B| + |B| := by
    simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (A+B) (-B)
  exact (hadd _ _).trans (add_le_add hD hI)

end Crossing.Contact
end
