module

public import Frontier.Model
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Limits on truncated graph layers. Integrable data on the common
compact set suffice. No differentiability or coarea assumption occurs. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {D K : Set (Model.X n)} {d ψ f : Model.X n → ℝ} {t : ℝ}

def layerRegion (D : Set (Model.X n)) (d ψ : Model.X n → ℝ) (a t : ℝ) :=
  D ∩ {x | d x ≤ t * ψ x + a * t^2}


theorem layerRegion_measurable (hD : IsCompact D) (hd : Continuous d)
    (hψ : Continuous ψ) (a t : ℝ) : MeasurableSet (layerRegion D d ψ a t) :=
  hD.measurableSet.inter
    (isClosed_le hd (show Continuous (fun x => t * ψ x + a * t^2) by fun_prop)).measurableSet

theorem layerRegion_thin (hD : IsCompact D) (hsub : K ⊆ D)
    (hk : ∀ x, x ∈ K ↔ d x ≤ 0) (hψ : Continuous ψ) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      ∀ x ∈ symmDiff (layerRegion D d ψ a t) K, |d x| ≤ C * |t| := by
  obtain ⟨M, hb⟩ := hD.exists_bound_of_continuousOn hψ.continuousOn
  refine ⟨|M| + |a|, by positivity, ?_⟩
  intro t ht x hx
  have hbound (hxD : x ∈ D) : |t * ψ x + a * t^2| ≤ (|M| + |a|) * |t| := by
    have hψ' := (hb x hxD).trans (le_abs_self M)
    rw [Real.norm_eq_abs] at hψ'
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, add_mul, mul_comm |t|]
    have ht' : |t| ^ 2 ≤ |t| := by
      simpa [sq] using mul_le_mul_of_nonneg_left ht (abs_nonneg t)
    exact add_le_add (mul_le_mul_of_nonneg_right hψ' (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ht' (abs_nonneg _))
  rcases mem_symmDiff.mp hx with ⟨hr, hnk⟩ | ⟨hK, hnr⟩
  · rw [abs_of_pos (lt_of_not_ge (mt (hk x).mpr hnk))]
    exact hr.2.trans ((le_abs_self _).trans (hbound hr.1))
  · have hlt : t * ψ x + a * t^2 < d x :=
      lt_of_not_ge (fun hh => hnr ⟨hsub hK, hh⟩)
    rw [abs_of_nonpos ((hk x).mp hK)]
    linarith only [hlt, (abs_le.mp (hbound (hsub hK))).1]

theorem layerRegion_indicator_eventually (hk : ∀ x, x ∈ K ↔ d x ≤ 0)
    (ψ f : Model.X n → ℝ) (a : ℝ) {x : Model.X n} (hx : x ∈ D) (hne : d x ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (layerRegion D d ψ a t).indicator f x = K.indicator f x := by
  have ht : Tendsto (fun t : ℝ => t * ψ x + a * t^2) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t * ψ x + a * t^2) by fun_prop).tendsto 0
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [ht.eventually_const_lt h] with t ht'
    have hr : x ∈ layerRegion D d ψ a t := ⟨hx, ht'.le⟩
    rw [indicator_of_mem hr, indicator_of_mem ((hk x).mpr h.le)]
  · filter_upwards [ht.eventually_lt_const h] with t ht'
    have hr : x ∉ layerRegion D d ψ a t := fun h' => ht'.not_ge h'.2
    rw [indicator_of_notMem hr, indicator_of_notMem (mt (hk x).mp h.not_ge)]

/-- Total weighted mass in the symmetric difference tends to zero. -/
theorem layerRegion_indicator_tendsto (hD : IsCompact D) (hm : MeasurableSet K)
    (hk : ∀ x, x ∈ K ↔ d x ≤ 0) (hd : Continuous d) (hψ : Continuous ψ)
    (hz : volume {x | d x = 0} = 0) (a : ℝ) (hf : IntegrableOn f D volume) :
    Tendsto (fun t => ∫ x in D, ‖(layerRegion D d ψ a t).indicator f x - K.indicator f x‖)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
  have h0 : ∀ᵐ x ∂volume, d x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hz
  have hi : Integrable f (volume.restrict D) := hf
  have hlim : Tendsto
      (fun t => ∫ x in D, ‖(layerRegion D d ψ a t).indicator f x - K.indicator f x‖)
      (𝓝 (0 : ℝ)) (𝓝 (∫ _x in D, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖f x‖ + ‖f x‖) ?_ ?_ (hi.norm.add hi.norm) ?_
    · exact Eventually.of_forall fun t =>
        ((hi.indicator (layerRegion_measurable hD hd hψ a t)).sub
          (hi.indicator hm)).norm.aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
      rw [norm_norm]
      exact (norm_sub_le _ _).trans
        (add_le_add (norm_indicator_le_norm_self f x) (norm_indicator_le_norm_self f x))
    · filter_upwards [ae_restrict_mem hD.measurableSet, ae_restrict_of_ae h0] with x hx hn
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [layerRegion_indicator_eventually hk ψ f a hx hn] with t ht
      simp only [ht, sub_self, norm_zero]
  simpa using hlim

theorem layerRegion_integral_tendsto (hD : IsCompact D) (hsub : K ⊆ D)
    (hm : MeasurableSet K) (hk : ∀ x, x ∈ K ↔ d x ≤ 0) (hd : Continuous d)
    (hψ : Continuous ψ) (hz : volume {x | d x = 0} = 0) (a : ℝ)
    (hf : IntegrableOn f D volume) :
    Tendsto (fun t => ∫ x in layerRegion D d ψ a t, f x) (𝓝 (0 : ℝ))
      (𝓝 (∫ x in K, f x)) := by
  have hi : Integrable f (volume.restrict D) := hf
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (layerRegion_indicator_tendsto hD hm hk hd hψ hz a hf)
  refine Eventually.of_forall fun t => ?_
  have hR := layerRegion_measurable hD hd hψ a t
  have hRsub : layerRegion D d ψ a t ⊆ D := inter_subset_left
  have h := norm_integral_le_integral_norm (μ := volume.restrict D)
    (fun x => (layerRegion D d ψ a t).indicator f x - K.indicator f x)
  rw [integral_sub (hi.indicator hR) (hi.indicator hm), setIntegral_indicator hR,
    setIntegral_indicator hm, inter_eq_right.mpr hRsub, inter_eq_right.mpr hsub] at h
  exact h

private theorem layer_quotient_bound {R : Set (Model.X n)} {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ x ∈ symmDiff R K, |d x| ≤ C * |t|) (f : Model.X n → ℝ) (x : Model.X n) :
    ‖(R.indicator (fun y => d y * f y) x - K.indicator (fun y => d y * f y) x) / t‖
      ≤ C * ‖f x‖ := by
  have h0 : 0 ≤ C * ‖f x‖ := mul_nonneg hC (norm_nonneg _)
  by_cases ht0 : t = 0
  · simpa [ht0] using h0
  have hd (hx : x ∈ symmDiff R K) : ‖(d x * f x) / t‖ ≤ C * ‖f x‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
      div_le_iff₀ (abs_pos.mpr ht0)]
    calc
      _ ≤ C * |t| * |f x| := mul_le_mul_of_nonneg_right (ht x hx) (abs_nonneg _)
      _ = _ := by ring
  by_cases hr : x ∈ R <;> by_cases hk : x ∈ K
  · simpa [indicator_of_mem hr, indicator_of_mem hk] using h0
  · simpa [indicator_of_mem hr, indicator_of_notMem hk] using
      hd (mem_symmDiff.mpr (Or.inl ⟨hr, hk⟩))
  · simpa [indicator_of_notMem hr, indicator_of_mem hk, neg_div] using
      hd (mem_symmDiff.mpr (Or.inr ⟨hk, hr⟩))
  · simpa [indicator_of_notMem hr, indicator_of_notMem hk] using h0

/-- The signed moment has zero first variation, even if the zero level
has positive measure. Its integrand vanishes on that level. -/
theorem layerRegion_moment_tendsto_nhds (hD : IsCompact D) (hsub : K ⊆ D)
    (hm : MeasurableSet K) (hk : ∀ x, x ∈ K ↔ d x ≤ 0) (hd : Continuous d)
    (hψ : Continuous ψ) (a : ℝ) (hf : IntegrableOn f D volume) :
    Tendsto (fun t => ((∫ x in layerRegion D d ψ a t, d x * f x) -
      ∫ x in K, d x * f x) / t) (𝓝 (0 : ℝ)) (𝓝 0) := by
  let g := fun x => d x * f x
  let F := fun t x => ((layerRegion D d ψ a t).indicator g x - K.indicator g x) / t
  have hi : Integrable f (volume.restrict D) := hf
  have hg : Integrable g (volume.restrict D) := by
    have hg' : IntegrableOn g D volume := by
      simpa only [g, mul_comm] using hf.mul_continuousOn hd.continuousOn hD
    exact hg'
  obtain ⟨C, hC, hthin⟩ := layerRegion_thin hD hsub hk hψ a
  have hlim : Tendsto (fun t => ∫ x in D, F t x)
      (𝓝 (0 : ℝ)) (𝓝 (∫ _x in D, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖f x‖)
      ?_ ?_ (hi.norm.const_mul C) ?_
    · exact Eventually.of_forall fun t =>
        (((hg.indicator (layerRegion_measurable hD hd hψ a t)).sub
          (hg.indicator hm)).div_const t).aestronglyMeasurable
    · have ht : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ))
      filter_upwards [ht.eventually_lt_const zero_lt_one] with t ht'
      exact Eventually.of_forall (layer_quotient_bound hC (hthin t ht'.le) f)
    · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      refine tendsto_const_nhds.congr' ?_
      by_cases hz : d x = 0
      · classical
        exact Eventually.of_forall fun t => by simp [F, g, indicator_apply, hz]
      · filter_upwards [layerRegion_indicator_eventually hk ψ g a hx hz] with t ht
        simp only [F, ht, sub_self, zero_div]
  have hlim' : Tendsto (fun t => ∫ x in D, F t x) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using hlim
  refine hlim'.congr' (Eventually.of_forall fun t => ?_)
  have hR := layerRegion_measurable hD hd hψ a t
  have hRsub : layerRegion D d ψ a t ⊆ D := inter_subset_left
  dsimp only [F]
  rw [integral_div, integral_sub (hg.indicator hR) (hg.indicator hm),
    setIntegral_indicator hR, setIntegral_indicator hm, inter_eq_right.mpr hRsub,
    inter_eq_right.mpr hsub]

theorem layerRegion_moment_tendsto (hD : IsCompact D) (hsub : K ⊆ D)
    (hm : MeasurableSet K) (hk : ∀ x, x ∈ K ↔ d x ≤ 0) (hd : Continuous d)
    (hψ : Continuous ψ) (a : ℝ) (hf : IntegrableOn f D volume) :
    Tendsto (fun t => ((∫ x in layerRegion D d ψ a t, d x * f x) -
      ∫ x in K, d x * f x) / t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds
    (layerRegion_moment_tendsto_nhds hD hsub hm hk hd hψ a hf)

end Crossing.Contact
end
