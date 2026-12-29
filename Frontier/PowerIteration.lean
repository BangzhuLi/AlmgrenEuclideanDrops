module

public import Frontier.PowerScales
public import Frontier.FrozenResidual

@[expose] public section

/-! Self-improvement of the derivative modulus. A bound t^k at
distance t^(k+2) yields t^(k+1) at distance t^(k+3). -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ}
  {k : ℕ} {s r B : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem power_oscillation_zero (hV : LipschitzOnWith L V (ball 0 r)) (hs : s < r) :
    PowerOscillation V (ball 0 s) 0 := by
  have h (z : X) (hz : z ∈ ball (0:X) s) : ‖fderiv ℝ V z‖ ≤ (L:ℝ) :=
    norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds (ball_subset_ball hs.le hz)) hV
  refine ⟨1,2*(L:ℝ),one_pos,by positivity,?_⟩
  intro x hx y hy t _ _ _
  rw [pow_zero,mul_one,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _ hx) (h _ hy))

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
private theorem centered_lipschitz {D : Set X} {x : X} {C a : ℝ}
    (hd : ∀ z ∈ D, DifferentiableAt ℝ V z)
    (hi : closedBall x (2*a) ⊆ D)
    (he : ∀ y ∈ closedBall x (2*a), ‖fderiv ℝ V x - fderiv ℝ V y‖ ≤ C) :
    LipschitzOnWith (Real.toNNReal C)
      (fun z => V z - fderiv ℝ V x z) (closedBall x (2*a)) := by
  refine (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) ?_ ?_
  · exact fun y hy => (hd y (hi hy)).sub (fderiv ℝ V x).differentiableAt
  intro y hy
  change ‖fderiv ℝ (V - ⇑(fderiv ℝ V x)) y‖₊ ≤ Real.toNNReal C
  rw [fderiv_sub (hd y (hi hy)) (fderiv ℝ V x).differentiableAt,(fderiv ℝ V x).fderiv]
  rw [← NNReal.coe_le_coe,coe_nnnorm,norm_sub_rev]
  exact (he y hy).trans (Real.le_coe_toNNReal _)

theorem power_oscillation_of_frozen_mean (hV : LipschitzOnWith L V (ball 0 r))
    (hd : ∀ x ∈ ball (0:X) r, DifferentiableAt ℝ V x)
    (hb : RadialUnit μ b) (hB : 0 ≤ B)
    (hf : ∀ x ∈ ball (0:X) r, ∃ R : X →L[ℝ] X, R.det ≠ 0 ∧ ‖R‖ ≤ 1 ∧
      (∀ a, ‖a‖ ≤ 2 * ‖R a‖) ∧ ∀ y t, 0 < t → closedBall y t ⊆ ball (0:X) r →
        ‖frozenMean μ b R V t y - V y‖ ≤ B * (‖y-x‖ + t) * t)
    (k : ℕ) (hs : s < r) :
    PowerOscillation V (ball 0 s) k := by
  induction k generalizing s with
  | zero => exact power_oscillation_zero hV hs
  | succ k ih =>
    obtain ⟨d,hsd,hdr⟩ := exists_between hs
    obtain ⟨ρ,C,hρ,hC,he⟩ := ih hdr
    let δ := min 1 (min (ρ/2) ((d-s)/2))
    let J := C*2^k
    have hδ : 0 < δ := by unfold δ; have := sub_pos.mpr hsd; positivity
    have hcost := radialKernelCost_nonneg μ b
    have hJ : 0 ≤ J := by unfold J; positivity
    let H := 3*B + 4 * radialKernelCost μ b * (lipschitzExtensionConstant X:ℝ)*J
    have hH : 0 ≤ H := by unfold H; positivity
    refine power_oscillation_of_affine hδ hH (fun z hz => hd z (ball_subset_ball hs.le hz)) ?_
    intro x hx t ht htδ
    obtain ⟨ht₁,htρ,htd⟩ := (show t ≤ 1 ∧ t ≤ ρ/2 ∧ t ≤ (d-s)/2 by
      simpa only [δ,le_min_iff] using htδ)
    let a := t^(k+2)
    have ha : 0 < a := by unfold a; positivity
    have hat : a ≤ t := pow_le_of_le_one ht.le ht₁ (by omega : k+2 ≠ 0)
    have hi : closedBall x (2*a) ⊆ ball (0:X) d := by
      intro z hz
      rw [mem_closedBall] at hz
      rw [mem_ball] at hx ⊢
      exact (dist_triangle z x 0).trans_lt (by linarith only [hz,hx,hat,htd])
    have hi' := hi.trans (ball_subset_ball hdr.le)
    have he' (z) (hz : z ∈ closedBall x (2*a)) :
        ‖fderiv ℝ V x - fderiv ℝ V z‖ ≤ C*(2*t)^k := by
      apply he x (ball_subset_ball hsd.le hx) z (hi hz) (2*t) (by positivity)
        (by linarith only [htρ])
      rw [mem_closedBall,dist_eq_norm] at hz
      rw [mul_pow]
      refine hz.trans (mul_le_mul_of_nonneg_right ?_ ha.le)
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (by omega : 1 ≤ k+2)
    have hL : (Real.toNNReal (C*(2*t)^k):ℝ)*t^2 ≤ J*a := by
      rw [Real.coe_toNNReal _ (by positivity),mul_pow]
      unfold J a
      exact le_of_eq (by ring)
    obtain ⟨R,hD,hR,hc,hf'⟩ := hf x (ball_subset_ball hs.le hx)
    obtain ⟨A,hA⟩ := frozen_affine_residual (centered_lipschitz hd hi' he')
      hb hD hR hc hB hf' ha ht₁ hi' hL
    exact ⟨A,fun w hw => hA w (by simpa only [a,pow_succ] using hw)⟩

end Crossing.Contact
end
