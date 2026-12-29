module

public import Frontier.HorizontalDensity

@[expose] public section

/-! Paper I Lemma 9.2 to §10.1. This file *uses* the interior
displacement estimate. It does not prove that estimate, and it does
not use the collar or weighted parts of the lemma. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {Ω : Set (Model.X n)} {A : ℕ → Set (Model.X n)}
  {Y : ℕ → Model.X n → Model.X n} {a φ : Model.X n → ℝ}
  {μ : Measure (Model.X n × Model.X n)} {δ : ℕ → ℝ}

/-- The sole analytic estimate requested in this interface. Its constant
may depend on the core field and its C¹ bound. The estimate is uniform
in the bounded Lipschitz weight at every sufficiently late index. -/
def InteriorDisplacementRate (A : ℕ → Set (Model.X n))
    (Y : ℕ → Model.X n → Model.X n) (δ : ℕ → ℝ) (Ω : Set (Model.X n)) : Prop :=
  ∀ V : Model.X n → Model.X n, ContDiff ℝ ∞ V → HasCompactSupport V → tsupport V ⊆ Ω →
    ∀ M : ℝ, 0 ≤ M → (∀ x, ‖V x‖ ≤ M) → (∀ x, ‖fderiv ℝ V x‖ ≤ M) →
    ∃ C : ℝ, ∀ᶠ j in atTop,
      ∀ g : Model.X n → ℝ, ∀ L : ℝ≥0, LipschitzWith L g → ∀ B : ℝ, (∀ z, ‖g z‖ ≤ B) →
        |∫ x in A j, g (Y j x - x) * Model.divField V x| ≤
          C * (B + (L:ℝ)) * (Real.sqrt (δ j) + δ j)

/-- The compactly supported smooth vector field has bounded value and
bounded derivative on the entire ambient space. -/
theorem smooth_test_direction (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (ho : tsupport φ ⊆ Ω) (v : Model.X n) :
    ∃ V : Model.X n → Model.X n, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ Ω ∧ (∀ x, Model.divField V x = fderiv ℝ φ x v) ∧
      ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖V x‖ ≤ M) ∧ ∀ x, ‖fderiv ℝ V x‖ ≤ M := by
  let V := fun x => φ x • v
  have hV : ContDiff ℝ ∞ V := hf.smul contDiff_const
  have hvc : HasCompactSupport V := hc.smul_right
  have hvo : tsupport V ⊆ Ω := (tsupport_smul_subset_left φ (fun _ => v)).trans ho
  obtain ⟨M,hM⟩ := hvc.exists_bound_of_continuous hV.continuous
  obtain ⟨D,hD⟩ := (hvc.fderiv ℝ).exists_bound_of_continuous
    (hV.continuous_fderiv (by simp))
  refine ⟨V,hV,hvc,hvo,?_,max M D,(norm_nonneg _).trans ((hM 0).trans (le_max_left _ _)),
    fun x => (hM x).trans (le_max_left _ _),fun x => (hD x).trans (le_max_right _ _)⟩
  intro x
  rw [divField_eq_traceDiv,traceDiv,show V = (fun z => φ z • v) from rfl,
    ((hf.differentiable (by simp) x).hasFDerivAt.smul_const v).fderiv]
  exact LinearMap.trace_smulRight (fderiv ℝ φ x).toLinearMap v

/-- A possibly divergent sequence of translations does not change
either norm of the displacement test. -/
theorem InteriorDisplacementRate.translated_test
    (he : InteriorDisplacementRate A Y δ Ω) (b : ℕ → Model.X n)
    (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ho : tsupport φ ⊆ Ω)
    (v : Model.X n) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ g : Model.X n → ℝ,
      ∀ L : ℝ≥0, LipschitzWith L g → ∀ B : ℝ, (∀ z, ‖g z‖ ≤ B) →
        |∫ x in A j, g (Y j x - b j - x) * fderiv ℝ φ x v| ≤
          C * (B + (L:ℝ)) * (Real.sqrt (δ j) + δ j) := by
  obtain ⟨V,hV,hvc,hvo,hdiv,M,hm,hM,hD⟩ := smooth_test_direction hf hc ho v
  obtain ⟨C,hC⟩ := he V hV hvc hvo M hm hM hD
  refine ⟨C,?_⟩
  filter_upwards [hC] with j hj g L hL B hB
  have hl : LipschitzWith L (fun z => g (z-b j)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_right] using hL.dist_le_mul (x-b j) (y-b j)
  have hh := hj _ L hl B (fun z => hB (z-b j))
  simp only [hdiv,sub_right_comm (Y j _) _ (b j)] at hh
  exact hh

theorem InteriorDisplacementRate.translated_test_tendsto
    (he : InteriorDisplacementRate A Y δ Ω) (hδ : Tendsto δ atTop (𝓝 0))
    (b : ℕ → Model.X n) (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (ho : tsupport φ ⊆ Ω) (v : Model.X n)
    {L : ℝ≥0} (ha : LipschitzWith L a) {B : ℝ} (hb : ∀ z, ‖a z‖ ≤ B) :
    Tendsto (fun j => ∫ x in A j, a (Y j x - b j - x) * fderiv ℝ φ x v)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := he.translated_test b hf hc ho v
  have ht := (hδ.sqrt.add hδ).const_mul (C * (B + (L:ℝ)))
  rw [Real.sqrt_zero,zero_add,mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hC] with j hj
  rw [sub_zero,Real.norm_eq_abs]
  exact hj a L ha B hb

/-- The argument applies to the exact output form of the vague source
subsequence, after relabeling the sequence by its chosen subsequence. -/
theorem InteriorDisplacementRate.horizontalConstant [IsFiniteMeasure μ]
    (he : InteriorDisplacementRate A Y δ Ω) (hδ : Tendsto δ atTop (𝓝 0))
    (ho : IsOpen Ω) (b : ℕ → Model.X n)
    (h : ∀ G : Model.X n × Model.X n → ℝ, Continuous G → HasCompactSupport G →
      Tendsto (fun j => ∫ x in A j, G (x,Y j x - b j - x)) atTop (𝓝 (∫ p, G p ∂μ)))
    (ha : Continuous a) (hs : HasCompactSupport a) :
    HorizontalConstant μ a Ω := by
  refine horizontalConstant_of_vague_smooth_weights (T := fun j x => Y j x - b j)
    ho h ?_ ha hs
  intro g hg hgc f hf hc hfo v _
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by simp)
  obtain ⟨B,hB⟩ := hgc.exists_bound_of_continuous hg.continuous
  exact he.translated_test_tendsto hδ b hf hc hfo v hL hB

/-- The rate is preserved by every cofinal change of index. -/
theorem InteriorDisplacementRate.subseq (he : InteriorDisplacementRate A Y δ Ω)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    InteriorDisplacementRate (A ∘ k) (Y ∘ k) (δ ∘ k) Ω := by
  intro V hV hc ho M hm hM hD
  obtain ⟨C,hC⟩ := he V hV hc ho M hm hM hD
  exact ⟨C,hk.eventually hC⟩

end Crossing.Contact
end