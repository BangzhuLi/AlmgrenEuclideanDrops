module

public import Frontier.ScaledMoll
public import LiMath.Analysis.StressDiv

@[expose] public section

/-! Uniform estimates for mollified fields followed by a fixed smooth map.
The divergence is uniformly bounded on compact sets. Multiplication by the
scale restores uniform Lipschitz bounds on each such set. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped NNReal
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]
    {F H : X → X} {L : ℝ≥0} {p : X → ℝ} {D : Set X}

/-- The constants are chosen before the smoothing scale. The compact set
may have empty interior and the outer map need not be globally Lipschitz. -/
theorem scaled_moll_trace_comp (hF : LipschitzWith L F) (hp : ContDiff ℝ 2 p)
    (hs : Function.support p ⊆ ball 0 1) (hpos : ∀ z, 0 ≤ p z)
    (hm : ∫ z, p z ∂μ = 1) (hH : ContDiff ℝ 2 H) (hD : IsCompact D) :
    ∃ B : ℝ≥0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      (∀ x ∈ D, |traceDiv (H ∘ moll μ p F h) x| ≤ (B : ℝ)) ∧
      LipschitzOnWith B (fun x => h * traceDiv (H ∘ moll μ p F h) x) D := by
  let T : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  let Q := fun z : X × (X →L[ℝ] X) => T ((fderiv ℝ H z.1).comp z.2)
  have hQ : ContDiff ℝ 1 Q := by
    have hd : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right le_rfl
    exact T.contDiff.comp ((hd.comp contDiff_fst).clm_comp contDiff_snd)
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn hF.continuous.continuousOn
  let E := closedBall (0 : X) (M + L) ×ˢ closedBall (0 : X →L[ℝ] X) (L : ℝ)
  have hE : IsCompact E := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨R, hR⟩ := hE.exists_bound_of_continuousOn hQ.continuous.continuousOn
  obtain ⟨C, hC⟩ := hQ.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hE
  obtain ⟨B, hB⟩ := scaled_moll_lip hF hp hs hpos hm
  let J := max (Real.toNNReal R) (C * max L B)
  refine ⟨J, ?_⟩
  intro h hh hh1
  let Y := moll μ p F h
  obtain ⟨hY, hYlip, hYnear⟩ := moll_smooth hF hp hs hpos hm hh
  have hinside (x : X) (hx : x ∈ D) : Y x ∈ closedBall (0 : X) (M + L) := by
    rw [mem_closedBall_zero_iff]
    calc
      ‖Y x‖ ≤ dist (Y x) (F x) + ‖F x‖ := by
        simpa only [dist_zero_right] using dist_triangle (Y x) (F x) 0
      _ ≤ (L : ℝ) * h + M := add_le_add (hYnear x) (hM x hx)
      _ ≤ (L : ℝ) + M := add_le_add (mul_le_of_le_one_right L.coe_nonneg hh1) le_rfl
      _ = M + L := add_comm _ _
  have hder (x : X) : ‖fderiv ℝ Y x‖ ≤ (L : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ hYlip
  have htrace (x : X) : traceDiv (H ∘ Y) x = Q (Y x, fderiv ℝ Y x) := by
    unfold traceDiv
    rw [fderiv_comp x (hH.differentiable (by norm_num) _)
      (show DifferentiableAt ℝ Y x from hY.differentiable (by norm_num) x)]
    rfl
  constructor
  · intro x hx
    have h := hR (Y x, fderiv ℝ Y x) ⟨hinside x hx, mem_closedBall_zero_iff.mpr (hder x)⟩
    rw [Real.norm_eq_abs, ← htrace] at h
    exact h.trans ((Real.le_coe_toNNReal R).trans
      (show (Real.toNNReal R : ℝ) ≤ (J : ℝ) from NNReal.coe_le_coe.mpr (le_max_left _ _)))
  · let G := fun x => (Y x, h • fderiv ℝ Y x)
    have hG : LipschitzWith (max L B) G := hYlip.prodMk (hB h hh)
    have hmap : MapsTo G D E := by
      intro x hx
      refine ⟨hinside x hx, mem_closedBall_zero_iff.mpr ?_⟩
      dsimp only [G]
      rw [norm_smul, Real.norm_of_nonneg hh.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hh1).trans (hder x)
    have he : (fun x => h * traceDiv (H ∘ Y) x) = Q ∘ G := by
      funext x
      rw [htrace]
      dsimp only [Function.comp_apply, Q, G]
      rw [ContinuousLinearMap.comp_smul, map_smul, smul_eq_mul]
    change LipschitzOnWith J (fun x => h * traceDiv (H ∘ Y) x) D
    rw [he]
    exact (hC.comp hG.lipschitzOnWith hmap).weaken (le_max_right _ _)

end Crossing.Contact
end
