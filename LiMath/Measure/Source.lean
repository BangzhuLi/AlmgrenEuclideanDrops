/-
The covering step modifies the proof of addHaar_image_le_mul_of_det_lt in
Mathlib/MeasureTheory/Function/Jacobian.lean (5ed2965256430c3649e86755f9576b54eca72435).
Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Released under the Apache License, Version 2.0.
Here the ball estimate uses the Lipschitz constant directly and the
result is applied to the inverse on the image of the slope map.
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
/-! Absolute continuity of the source measure in the slope coordinates of §5. -/
open Set MeasureTheory MeasureTheory.Measure Filter Metric Module
open scoped ENNReal NNReal Topology
noncomputable section

namespace LiMath.Measure.Source

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {K : Set X} {p : X → X}

/-- The usual dimension-power bound for the image, even for nonmeasurable sets.
The countable covering step is adapted from Mathlib's Jacobian argument. -/
theorem lipschitzOn_image_le (μ : Measure X) [μ.IsAddHaarMeasure]
    {C : ℝ≥0} (hL : LipschitzOnWith C p K) :
    μ (p '' K) ≤ ENNReal.ofReal ((C : ℝ) ^ finrank ℝ X) * μ K := by
  let m := ENNReal.ofReal ((C : ℝ) ^ finrank ℝ X)
  have hball (x : X) (hK : x ∈ K) (r : ℝ) (hr : 0 ≤ r) :
      μ (p '' (K ∩ closedBall x r)) ≤ m * μ (closedBall x r) := by
    have hs : p '' (K ∩ closedBall x r) ⊆ closedBall (p x) ((C : ℝ) * r) := by
      rintro _ ⟨y, ⟨hy, hyr⟩, rfl⟩
      exact (hL.dist_le_mul y hy x hK).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hyr) C.coe_nonneg)
    refine (measure_mono hs).trans_eq ?_
    rw [addHaar_closedBall_mul μ (p x) C.coe_nonneg hr]
    rw [addHaar_closedBall' μ 0 hr, addHaar_closedBall' μ x hr]
  have hb : ∀ᶠ a in 𝓝[>] (0 : ℝ≥0∞), μ (p '' K) ≤ m * (μ K + a) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [mem_Ioi] at ha
    obtain ⟨t, r, hc, ht, hr, hcov, hsum⟩ :=
      Besicovitch.exists_closedBall_covering_tsum_measure_le μ ha.ne' (fun _ => Ioi 0) K
        (fun _ _ δ δpos => ⟨δ / 2, by simp [half_pos δpos, δpos]⟩)
    have : Encodable t := hc.toEncodable
    calc
      μ (p '' K) ≤ μ (⋃ x : t, p '' (K ∩ closedBall x (r x))) := by
        rw [biUnion_eq_iUnion] at hcov
        rw [← image_iUnion, ← inter_iUnion]
        exact measure_mono (image_mono (subset_inter (Subset.refl _) hcov))
      _ ≤ ∑' x : t, μ (p '' (K ∩ closedBall x (r x))) := measure_iUnion_le _
      _ ≤ ∑' x : t, m * μ (closedBall x (r x)) :=
        ENNReal.tsum_le_tsum (fun x => hball x (ht x.2) (r x) (show 0 < r x from hr x x.2).le)
      _ ≤ m * (μ K + a) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
  have hl : Tendsto (fun a => m * (μ K + a)) (𝓝[>] 0) (𝓝 (m * (μ K + 0))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    apply ENNReal.Tendsto.const_mul (tendsto_const_nhds.add tendsto_id)
    simp only [m, ENNReal.ofReal_ne_top, Ne, or_true, not_false_iff]
  rw [add_zero] at hl
  exact ge_of_tendsto hl hb

/-- A left inverse Lipschitz on the image makes the source absolutely
continuous after pushing along the change of coordinates. -/
theorem source_ac {C : ℝ≥0} {r : X → X} (hk : MeasurableSet K)
    (hp : AEMeasurable p (μ.restrict K)) (hr : LeftInvOn r p K)
    (hL : LipschitzOnWith C r (p '' K)) : (μ.restrict K).map p ≪ μ := by
  refine AbsolutelyContinuous.mk fun N hN hn => ?_
  rw [Measure.map_apply_of_aemeasurable hp hN, Measure.restrict_apply' hk]
  have hsub : (p ⁻¹' N) ∩ K ⊆ r '' (N ∩ p '' K) := by
    rintro x ⟨hx, hxK⟩
    exact ⟨p x, ⟨hx, ⟨x, hxK, rfl⟩⟩, hr hxK⟩
  refine measure_mono_null hsub ?_
  have h0 : μ (N ∩ p '' K) = 0 := measure_mono_null inter_subset_left hn
  have h := lipschitzOn_image_le μ (hL.mono (show N ∩ p '' K ⊆ p '' K from inter_subset_right))
  rw [h0, mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

/-- An equivalent input supplied directly on the subtype. No global
extension of the inverse is required. -/
theorem source_ac_of_antilipschitz {C : ℝ≥0} (hk : MeasurableSet K)
    (hp : AEMeasurable p (μ.restrict K))
    (ha : AntilipschitzWith C (fun x : K => p x)) : (μ.restrict K).map p ≪ μ := by
  have hi : InjOn p K := by
    intro x hx y hy he
    have hxy : (⟨x, hx⟩ : K) = ⟨y, hy⟩ := ha.injective he
    exact congrArg Subtype.val hxy
  have hr := hi.leftInvOn_invFunOn
  refine source_ac (C := C) hk hp hr ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [hr hx, hr hy]
  exact ha ⟨x, hx⟩ ⟨y, hy⟩

end LiMath.Measure.Source
