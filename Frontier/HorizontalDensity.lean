module

public import Frontier.HorizontalLimit
public import Frontier.HorizontalAverage

@[expose] public section

/-! Recover the horizontal distributional equation for compactly
supported continuous weights and C¹ source tests. The two smooth
approximations take place only against the fixed finite limit law, so
no uniform Lipschitz bound on the approximating weights is required. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {Ω : Set (Model.X n)} {A : ℕ → Set (Model.X n)}
  {T : ℕ → Model.X n → Model.X n} {a : Model.X n → ℝ}
  {μ : Measure (Model.X n × Model.X n)} [IsFiniteMeasure μ]

private theorem horizontalConstant_of_smooth_sequence
    (ho : IsOpen Ω) {g : ℕ → Model.X n → ℝ} {B : ℝ}
    (hg : ∀ j, Continuous (g j)) (hB : ∀ j x, ‖g j x‖ ≤ B)
    (hga : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (a x)))
    (hz : ∀ j : ℕ, ∀ f : Model.X n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ Ω → ∀ v : Model.X n, ‖v‖ = 1 →
      (∫ p, g j p.2 * fderiv ℝ f p.1 v ∂μ) = 0) :
    HorizontalConstant μ a Ω := by
  apply horizontalConstant_of_unit
  intro f hf hc hfo v hv
  obtain ⟨r,hr,hsub⟩ := hc.isCompact.exists_cthickening_subset_open ho hfo
  let R := fun j : ℕ => 1/((j:ℝ)+1)
  have hR : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose K hK hKs hKn hKi using fun j => horizontal_kernel n (show 0 < R j by unfold R; positivity)
  let F := fun j => horizontalAverage (K j) f
  have hF (j : ℕ) := horizontalAverage_smooth (hK j) (hKs j) hf.continuous hc
  let D := fderiv ℝ f
  have hD : Continuous D := hf.continuous_fderiv one_ne_zero
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hD
  let q := fun (j : ℕ) (p : Model.X n × Model.X n) =>
    g j p.2 * horizontalAverage (K j) D p.1 v
  have hcont (j : ℕ) : Continuous (q j) := by
    have hh : Continuous (horizontalAverage (K j) D) := by
      have he : horizontalAverage (K j) D = fderiv ℝ (F j) :=
        funext fun x => (horizontalAverage_fderiv (hK j).continuous hf hc x).symm
      rw [he]
      exact (hF j).1.continuous_fderiv (by simp)
    exact ((hg j).comp continuous_snd).mul
      ((hh.comp continuous_fst).clm_apply continuous_const)
  have hlim : Tendsto (fun j => ∫ p, q j p ∂μ) atTop
      (𝓝 (∫ p, a p.2 * fderiv ℝ f p.1 v ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B * (M * ‖v‖))
      (fun j => (hcont j).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro j
      refine Eventually.of_forall fun p => ?_
      unfold q
      rw [norm_mul]
      apply mul_le_mul (hB j p.2) _
        (norm_nonneg _) ((norm_nonneg _).trans (hB 0 0))
      exact ((horizontalAverage (K j) D p.1).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right
          (horizontalAverage_norm_le (hKs j) (hKn j) (hKi j) hD hM p.1) (norm_nonneg v))
    · refine Eventually.of_forall fun p => ?_
      have he := horizontalAverage_tendsto hKs hKn hKi hR hD p.1
      have hv' : Continuous (fun L : Model.X n →L[ℝ] ℝ => L v) :=
        continuous_id.clm_apply continuous_const
      exact (hga p.2).mul ((hv'.tendsto _).comp he)
  apply tendsto_nhds_unique hlim
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hR.eventually (gt_mem_nhds hr)] with j hj
  have hF' : tsupport (F j) ⊆ Ω :=
    (horizontalAverage_support ((hKs j).trans (ball_subset_ball hj.le))).trans hsub
  have he := hz j (F j) (hF j).1 (hF j).2 hF' v hv
  unfold F at he
  simp only [horizontalAverage_fderiv (hK j).continuous hf hc] at he
  exact he.symm

/-- Only one given weight is used in this version. The test error
assumption is restricted to smooth core fields in unit directions. -/
theorem horizontalConstant_of_vague_smooth_unit
    (ho : IsOpen Ω)
    (h : ∀ G : Model.X n × Model.X n → ℝ, Continuous G → HasCompactSupport G →
      Tendsto (fun j => ∫ x in A j, G (x,T j x - x)) atTop (𝓝 (∫ p, G p ∂μ)))
    (ha : Continuous a) (hs : HasCompactSupport a)
    (he : ∀ f : Model.X n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω →
      ∀ v : Model.X n, ‖v‖ = 1 →
        Tendsto (fun j => ∫ x in A j, a (T j x - x) * fderiv ℝ f x v) atTop (𝓝 0)) :
    HorizontalConstant μ a Ω := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous ha
  refine horizontalConstant_of_smooth_sequence (g := fun _ => a) (B := B)
    ho (fun _ => ha) (fun _ => hB) (fun _ => tendsto_const_nhds) ?_
  intro _ f hf hc hfo v hv
  exact tendsto_nhds_unique (vague_directional_tendsto h ha hs
    (hf.of_le (by simp)) hc v) (he f hf hc hfo v hv)

theorem horizontalConstant_of_smooth_weights
    (ho : IsOpen Ω)
    (hz : ∀ g : Model.X n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ f : Model.X n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω →
      ∀ v : Model.X n, ‖v‖ = 1 → (∫ p, g p.2 * fderiv ℝ f p.1 v ∂μ) = 0)
    (ha : Continuous a) (hs : HasCompactSupport a) :
    HorizontalConstant μ a Ω := by
  let R := fun j : ℕ => 1/((j:ℝ)+1)
  have hR : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose K hK hKs hKn hKi using fun j => horizontal_kernel n (show 0 < R j by unfold R; positivity)
  have hg (j : ℕ) := horizontalAverage_smooth (hK j) (hKs j) ha hs
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous ha
  exact horizontalConstant_of_smooth_sequence (g := fun j => horizontalAverage (K j) a)
    (B := B) ho (fun j => (hg j).1.continuous)
    (fun j => horizontalAverage_norm_le (hKs j) (hKn j) (hKi j) ha hB)
    (horizontalAverage_tendsto hKs hKn hKi hR ha)
    (fun j => hz _ (hg j).1 (hg j).2)

/-- It suffices to have the prelimit test estimate for smooth compactly
supported weights and smooth interior tests in unit directions. -/
theorem horizontalConstant_of_vague_smooth_weights
    (ho : IsOpen Ω)
    (h : ∀ G : Model.X n × Model.X n → ℝ, Continuous G → HasCompactSupport G →
      Tendsto (fun j => ∫ x in A j, G (x,T j x - x)) atTop (𝓝 (∫ p, G p ∂μ)))
    (he : ∀ g : Model.X n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ f : Model.X n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω →
      ∀ v : Model.X n, ‖v‖ = 1 →
        Tendsto (fun j => ∫ x in A j, g (T j x - x) * fderiv ℝ f x v) atTop (𝓝 0))
    (ha : Continuous a) (hs : HasCompactSupport a) :
    HorizontalConstant μ a Ω := by
  refine horizontalConstant_of_smooth_weights ho ?_ ha hs
  intro g hg hgc f hf hc hfo v hv
  exact tendsto_nhds_unique (vague_directional_tendsto h hg.continuous hgc
    (hf.of_le (by simp)) hc v) (he g hg hgc f hf hc hfo v hv)

end Crossing.Contact
end