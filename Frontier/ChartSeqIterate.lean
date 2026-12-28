import Frontier.ChartSeqAxes

/-! Make the power iteration uniform in the source. The derivative bound,
radius, error budget and a radial kernel are shared. Each function is
allowed its own elliptic frame at each point. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {V : X → X} {L : ℝ≥0} {b : X → ℝ}
  {k : ℕ} {s r B : ℝ}


omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
private theorem seq_centered_lipschitz {D : Set X} {x : X} {C a : ℝ}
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


variable {F : ℕ → X → X}

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem chartSequenceLift_diff (hV : ∀ i, LipschitzOnWith L (F i) (ball 0 r))
    (hd : ∀ i, ∀ x ∈ ball (0:X) r, DifferentiableAt ℝ (F i) x) (hs : s < r) :
    ∀ z ∈ chartSequenceDomain (ball (0:X) s), DifferentiableAt ℝ (chartSequenceLift F) z ∧
      ‖fderiv ℝ (chartSequenceLift F) z‖ ≤ (L:ℝ) := by
  rintro _ ⟨i,x,hx,rfl⟩
  have hi := ball_subset_ball hs.le hx
  have h := hd i x hi
  exact ⟨(chartSequenceLift_hasFDerivAt h).differentiableAt,
    (chartSequenceLift_norm h).trans
      (norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hi) (hV i))⟩

theorem chartSequenceLift_power (hV : ∀ i, LipschitzOnWith L (F i) (ball 0 r))
    (hd : ∀ i, ∀ x ∈ ball (0:X) r, DifferentiableAt ℝ (F i) x)
    (hb : RadialUnit μ b) (hB : 0 ≤ B)
    (hf : ∀ i, ∀ x ∈ ball (0:X) r, ∃ R : X →L[ℝ] X, R.det ≠ 0 ∧ ‖R‖ ≤ 1 ∧
      (∀ a, ‖a‖ ≤ 2 * ‖R a‖) ∧ ∀ y t, 0 < t → closedBall y t ⊆ ball (0:X) r →
        ‖frozenMean μ b R (F i) t y - F i y‖ ≤ B * (‖y-x‖ + t) * t)
    (k : ℕ) (hs : s < r) :
    PowerOscillation (chartSequenceLift F) (chartSequenceDomain (ball 0 s)) k := by
  induction k generalizing s with
  | zero =>
    have hD := chartSequenceLift_diff hV hd hs
    refine ⟨1,2*(L:ℝ),one_pos,by positivity,?_⟩
    intro x hx y hy t _ _ _
    rw [pow_zero,mul_one,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hD _ hx).2 (hD _ hy).2)
  | succ k ih =>
    have hD := chartSequenceLift_diff hV hd hs
    obtain ⟨d,hsd,hdr⟩ := exists_between hs
    obtain ⟨ρ,C,hρ,hC,he⟩ := ih hdr
    let δ := min 1 (min (ρ/2) ((d-s)/2))
    let J := C*2^k
    have hδ : 0 < δ := by unfold δ; have := sub_pos.mpr hsd; positivity
    have hcost := radialKernelCost_nonneg μ b
    have hJ : 0 ≤ J := by unfold J; positivity
    let H := 3*B + 4 * radialKernelCost μ b * (lipschitzExtensionConstant X:ℝ)*J
    have hH : 0 ≤ H := by unfold H; positivity
    refine power_oscillation_of_affine (k := k) (lt_min hδ (by norm_num : (0:ℝ) < 1/4))
      hH (fun z hz => (hD z hz).1) ?_
    rintro _ ⟨i,x,hx,rfl⟩ t ht ht'
    obtain ⟨htδ,htq⟩ := le_min_iff.mp ht'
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
        ‖fderiv ℝ (F i) x - fderiv ℝ (F i) z‖ ≤ C*(2*t)^k := by
      refine (chartSequenceLift_lower (hd i x (ball_subset_ball hs.le hx))
        (hd i z (hi' hz))).trans (he _
          ⟨i,x,ball_subset_ball hsd.le hx,rfl⟩ _ ⟨i,z,hi hz,rfl⟩ (2*t)
          (by positivity) (by linarith only [htρ]) ?_)
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
      simp only [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
      rw [mem_closedBall,dist_eq_norm] at hz
      rw [mul_pow]
      refine hz.trans (mul_le_mul_of_nonneg_right ?_ ha.le)
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (by omega : 1 ≤ k+2)
    have hL : (Real.toNNReal (C*(2*t)^k):ℝ)*t^2 ≤ J*a := by
      rw [Real.coe_toNNReal _ (by positivity),mul_pow]
      unfold J a
      exact le_of_eq (by ring)
    obtain ⟨R,hD,hR,hc,hf'⟩ := hf i x (ball_subset_ball hs.le hx)
    obtain ⟨A,hA⟩ := frozen_affine_residual (seq_centered_lipschitz (hd i) hi' he')
      hb hD hR hc hB hf' ha ht₁ hi' hL
    exact ⟨_,chartSequenceLift_affine ht htq A (fun w hw => hA w (by simpa only [a,pow_succ] using hw))⟩


end Crossing.Contact
end