module

public import Frontier.RadialGauss
public import Frontier.ConcaveVariation
public import Frontier.BodyPerimeter
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Frontier.PerimeterSurface

@[expose] public section

/-! Continuous unit normal data suffice to calibrate the variational
perimeter. A partition of unity preserves the unit ball constraint. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology ENNReal Manifold
noncomputable section
namespace Crossing.Contact

/-- Smooth approximation of continuous closed-set data in the unit
ball, with the same global norm constraint. -/
theorem unit_ball_smooth_approximation {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} {N : X → Y} (hs : IsClosed s) (hc : ContinuousOn N s)
    (hb : ∀ x ∈ s, ‖N x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : X → Y, ContDiff ℝ 1 V ∧ (∀ x, ‖V x‖ ≤ 1) ∧ ∀ x ∈ s, dist (V x) (N x) < ε := by
  let t : X → Set Y := fun x => closedBall 0 1 ∩ {z | x ∈ s → z ∈ ball (N x) ε}
  have ht (x : X) : Convex ℝ (t x) := (convex_closedBall (0:Y) 1).inter
    (convex_ball (N x) ε).setOfPred_const_imp
  have hloc (x : X) : ∃ U ∈ 𝓝 x, ∃ F : X → Y, ContDiffOn ℝ 1 F U ∧
      ∀ y ∈ U, F y ∈ t y := by
    by_cases hx : x ∈ s
    · have hcont : ∀ᶠ y in 𝓝[s] x, N y ∈ ball (N x) ε := (hc x hx) (ball_mem_nhds _ hε)
      have hU := eventually_nhdsWithin_iff.mp hcont
      refine ⟨_,hU,fun _ => N x,contDiffOn_const,fun y hy => ⟨?_,fun hys => ?_⟩⟩
      · rw [mem_closedBall,dist_zero_right]
        exact hb _ hx
      · rw [mem_ball,dist_comm]
        exact hy hys
    · refine ⟨sᶜ,hs.isOpen_compl.mem_nhds hx,fun _ => 0,contDiffOn_const,?_⟩
      exact fun _ hy => ⟨by simp,fun h => (hy h).elim⟩
  obtain ⟨V,hV⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, X) (n := 1) ht
    (fun x => by
      obtain ⟨U,hU,F,hF,hm⟩ := hloc x
      exact ⟨U,hU,F,hF.contMDiffOn,hm⟩)
  exact ⟨V,V.contMDiff.contDiff,fun x => by
      simpa only [mem_closedBall,dist_zero_right] using (hV x).1,
    fun x hx => (hV x).2 hx⟩

variable {n : ℕ} {K : Set (Model.X n)} {N : Model.X n → Model.X n}
  {σ : Measure (Model.X n)} {r : ℝ}

/-- Calibration by continuous boundary data gives the exact mass of σ,
without identifying σ with Hausdorff measure. -/
theorem perimeter_eq_surface_of_continuous (hk : Model.body K)
    (hN : ContinuousOn N (skin K)) (ho : ∀ y v, Outer K y v → N y = v)
    (hσ : σ (skin K) < ⊤) (hG : GaussLaw K N volume σ) :
    Model.perimeter K = σ (skin K) := by
  have hu (y : Model.X n) (hy : y ∈ skin K) : ‖N y‖ = 1 := by
    obtain ⟨v,hv⟩ := hy
    rw [ho _ _ hv]
    exact hv.2.1
  have hS : IsClosed (skin K) := by
    rw [skin_eq_frontier hk.1.isClosed hk.2.1 hk.2.2]
    exact isClosed_frontier
  apply le_antisymm
  · unfold Model.perimeter Model.perimeterIn
    refine iSup_le fun V => iSup_le fun ht => ?_
    have h := hG V (ht.1.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk.1)
    simp only [divField_eq_traceDiv,h.2.2]
    rw [ENNReal.ofReal_le_iff_le_toReal hσ.ne]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    have hbound : ‖∫ y in skin K, inner ℝ (N y) (V y) ∂σ‖ ≤ 1 * σ.real (skin K) := by
      apply norm_setIntegral_le_of_norm_le_const hσ
      intro y hy
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hu _ hy,one_mul]
      exact ht.2.2.2 _
    simpa only [one_mul,Measure.real] using hbound
  · have hp := body_perimeter_lt_top hk
    apply (ENNReal.toReal_le_toReal hσ.ne hp.ne).mp
    have hlim : Tendsto (fun ε : ℝ => σ.real (skin K) * (1-ε))
        (𝓝[>] 0) (𝓝 ((σ (skin K)).toReal)) := by
      simpa only [sub_zero,mul_one,Measure.real] using
        (show Continuous (fun ε : ℝ => σ.real (skin K) * (1-ε)) by fun_prop).continuousWithinAt
          (x := 0) (s := Ioi 0) |>.tendsto
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨V,hv,hb,hnear⟩ := unit_ball_smooth_approximation hS hN
      (fun y hy => (hu _ hy).le) (show 0 < ε from hε)
    have htest := integral_traceDiv_le_perimeter hk.1.isBounded ⟨hk.1.measurableSet,hp⟩ hv hb
    obtain ⟨_,hI,hdiv⟩ := hG V
      (hv.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk.1)
    have hlow : (∫ _ in skin K, (1-ε) ∂σ) ≤ ∫ y in skin K, inner ℝ (N y) (V y) ∂σ := by
      have hC : IntegrableOn (fun _ => 1-ε) (skin K) σ := integrableOn_const hσ.ne
      refine integral_mono_ae hC hI ?_
      filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
      have hnear' := hnear y hy
      rw [dist_comm,dist_eq_norm] at hnear'
      have hu' := real_inner_le_norm (N y) (N y - V y)
      rw [inner_sub_right,real_inner_self_eq_norm_sq,hu _ hy,one_mul,one_pow] at hu'
      change 1-ε ≤ inner ℝ (N y) (V y)
      linarith only [hu',hnear']
    rw [setIntegral_const,smul_eq_mul] at hlow
    exact hlow.trans (hdiv.symm.trans_le htest)

/-- Positive dimension forces strictly positive mass. -/
theorem skin_mass_pos (hn : 1 ≤ n) (hk : Model.body K)
    (hG : SmoothGaussLaw K N volume σ) : 0 < σ (skin K) := by
  have div : traceDiv (fun x : Model.X n => x) = fun _ => (n : ℝ) := by
    funext x
    have hd : HasFDerivAt (fun y : Model.X n => y) (ContinuousLinearMap.id ℝ (Model.X n)) x :=
      hasFDerivAt_id (𝕜 := ℝ) x
    rw [traceDiv,hd.fderiv]
    simp [Model.X]
  have hp : 0 < (∫ y in skin K, inner ℝ (N y) y ∂σ) := by
    rw [← hG (fun x => x) contDiff_id,div,setIntegral_const,smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos (measure_pos_of_nonempty_interior volume hk.2.2).ne'
      hk.1.measure_lt_top.ne) (Nat.cast_pos.mpr hn)
  by_contra! h
  have hz := Measure.restrict_eq_zero.mpr (le_bot_iff.mp h)
  rw [hz,integral_zero_measure] at hp
  exact lt_irrefl _ hp

/-- The signed-support gradient on the skin obeys the stronger boundary
Lipschitz bound 1/r. No regularity at medial points is required. -/
theorem signed_normal_skin_lipschitz (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) :
    LipschitzOnWith (Real.toNNReal (1/r)) (gradient (signedSupport K)) (skin K) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  rintro x ⟨u,hu⟩ y ⟨v,hv⟩
  rw [signedSupport_gradient_outer hn hk hr hs hu,signedSupport_gradient_outer hn hk hr hs hv,
    Real.coe_toNNReal _ (by positivity),one_div,← div_eq_inv_mul,le_div_iff₀ hr,mul_comm]
  exact inner_spheres_lipschitz hs hr hu hv

/-- The actual outward field produces a positive finite measure on the
frontier. It computes the variational perimeter and all Lipschitz fluxes.
Identification with Hausdorff measure is separate. -/
theorem signed_flux_measure (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) :
    let N := gradient (signedSupport K)
    ∃ σ : Measure (Model.X n), IsFiniteMeasure σ ∧ σ (frontier K)ᶜ = 0 ∧
      0 < σ (frontier K) ∧ SmoothGaussLaw K N volume σ ∧ GaussLaw K N volume σ ∧
      Model.perimeter K = σ (frontier K) ∧
      ∀ W : Model.X n → Model.X n, ContDiff ℝ 1 W →
        (∫ x in K, traceDiv W x) = ∫ y in frontier K, inner ℝ (N y) (W y) ∂σ := by
  intro N
  have ho : ∀ y v, Outer K y v → N y = v :=
    fun _ _ hv => signedSupport_gradient_outer hn hk hr hs hv
  have hN : ContinuousOn N (skin K) := (signed_normal_skin_lipschitz hn hk hr hs).continuousOn
  obtain ⟨σ,hf,hsub,hg,hG⟩ := gauss_of_continuous_normal volume hk.1 hk.2.1 hk.2.2 hN ho
  rw [← skin_eq_frontier hk.1.isClosed hk.2.1 hk.2.2]
  refine ⟨σ,hf,hsub,skin_mass_pos hn hk hg,hg,hG,
    perimeter_eq_surface_of_continuous hk hN ho (measure_lt_top _ _) hG,?_⟩
  exact fun W hW => (hG W
    (hW.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk.1)).2.2

end Crossing.Contact
end
