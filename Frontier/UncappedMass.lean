import Frontier.SmoothMass

/-! Passage from bounded smooth tests to the original forward gradient.
First smooth a bounded-slope potential. Then let the cap tend to infinity. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex LiMath.Analysis OAI.WeakMTWTransport
variable {n : ℕ} {K E : Set (Model.X n)} {u N p : Model.X n → Model.X n}
    {L C : ℝ≥0} {g φ f : Model.X n → ℝ} {a : ℝ}
    {H : Model.X n → Model.X n →L[ℝ] Model.X n}

/-- The common passage uses nonnegativity of the stress density, not
integrability or strong convergence of the limiting derivatives. -/
theorem forward_mass_limit (hk : Model.body K) (hg : ContDiff ℝ 2 g)
    (hp : AEMeasurable p (volume.restrict K)) (ha : (volume.restrict K).map p ≪ volume)
    {V : ℕ → Model.X n → Model.X n} {A : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
    {B : Model.X n → ℝ} (hb : IntegrableOn B K volume) (hm : ∀ j, Measurable (V j))
    (hbound : ∀ j, ∀ᵐ x ∂volume.restrict K, ‖V j (p x)‖ ≤ B x)
    (hj : ∀ j, ForwardMass K p f g (V j) (A j))
    (ht : ∀ᵐ y ∂volume, Tendsto (fun j => V j y) atTop (𝓝 (gradient φ y)) ∧
      Tendsto (fun j => A j y) atTop (𝓝 (H y))) :
    ForwardMass K p f g (gradient φ) H := by
  have hlim := ae_of_ae_map hp (ht.filter_mono ha.ae_le)
  have hcost := gradient_cost_converges (Y := fun j => V j ∘ p) (y := gradient φ ∘ p)
    hk hg hb (fun j => (hm j).comp_aemeasurable hp)
    hbound (hlim.mono fun _ h => h.1)
  refine integral_limit_le_of_nonneg_tendsto (fun j => (hj j).1)
    (fun j => (hj j).2.1) (fun j => (hj j).2.2) hcost ?_
  filter_upwards [hlim] with x hx
  have hc : Continuous (fun T : Model.X n →L[ℝ] Model.X n => T.comp (fderiv ℝ p x)) :=
    continuous_id.clm_comp continuous_const
  exact ((forwardWork_continuous (normal ∘ p) f 0 x).tendsto _).comp ((hc.tendsto _).comp hx.2)

theorem forward_mass_lipschitz (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (hN : ContDiff ℝ 2 N) (ho : ∀ y v, Outer K y v → N y = v)
    (hlaw : BoundaryLaw K (fun x => a - g x)) (hg : ContDiff ℝ 2 g) (hg' : ConvexOn ℝ K g)
    (hφ : ConvexOn ℝ univ φ) (hL : LipschitzWith C φ)
    (hH : ∀ᵐ z ∂volume, HessianAt φ (H z) z) :
    ForwardMass K (slope (envelope K) u 0) (fun x => a - g x) g (gradient φ) H := by
  obtain ⟨ψ,hψ⟩ := convex_gradient_sequence hφ hL
  obtain ⟨_,hp,ha,_,_⟩ := interior_slope_geometry hn hk hu hl
  have hB : IntegrableOn (fun _ => (C : ℝ)) K volume :=
    continuousOn_const.integrableOn_compact hk.1
  refine forward_mass_limit (V := fun j => gradient (ψ j)) (A := fun j => fderiv ℝ (gradient (ψ j)))
    hk hg hp ha hB (fun j => gradient_measurable _) (fun j => Eventually.of_forall fun _ =>
      gradient_norm_le_lip (hψ.1 j).2.2 _) ?_ (hH.mono fun _ h => hψ.2 _ _ h)
  intro j
  exact forward_mass_smooth hn hk hu hl hc hN ho hlaw hg hg'
    (smooth_gradient_C1 (hψ.1 j).1) (gradient_norm_le_lip (hψ.1 j).2.2)
    (smooth_gradient_psd (hψ.1 j).1 (hψ.1 j).2.1)

theorem forward_mass_uncapped (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (hN : ContDiff ℝ 2 N) (ho : ∀ y v, Outer K y v → N y = v)
    (hlaw : BoundaryLaw K (fun x => a - g x)) (hg : ContDiff ℝ 2 g) (hg' : ConvexOn ℝ K g)
    (hφ : ConvexOn ℝ univ φ) (hH : ∀ᵐ z ∂volume, HessianAt φ (H z) z) :
    let p := slope (envelope K) u 0
    IntegrableOn (gradient φ ∘ p) K volume →
    ForwardMass K p (fun x => a - g x) g (gradient φ) H := by
  intro p hi
  obtain ⟨_,hp,ha,_,_⟩ := interior_slope_geometry hn hk hu hl
  choose Φ A hcφ hL _ hA hcap using fun j : ℕ => forward_hessian_cap hφ hH j
  refine forward_mass_limit (V := fun j => gradient (Φ j)) (A := A)
    hk hg hp ha hi.norm (fun j => gradient_measurable _) ?_ ?_ ?_
  · intro j
    exact ae_of_ae_map hp (((hcap j).mono fun _ h => h.1).filter_mono ha.ae_le)
  · intro j
    exact forward_mass_lipschitz hn hk hu hl hc hN ho hlaw hg hg' (hcφ j) (hL j) (hA j)
  · filter_upwards [ae_all_iff.mpr hcap] with y hy
    have ht : ∀ᶠ j : ℕ in atTop, gradient (Φ j) y = gradient φ y ∧ A j y = H y := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖gradient φ y‖)]
        with j hj
      exact (hy j).2 (by simpa only [NNReal.coe_natCast] using hj)
    exact ⟨tendsto_const_nhds.congr' (ht.mono fun _ h => h.1.symm),
      tendsto_const_nhds.congr' (ht.mono fun _ h => h.2.symm)⟩

end Crossing.Contact
end
