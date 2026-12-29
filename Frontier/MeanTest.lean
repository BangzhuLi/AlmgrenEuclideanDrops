module

public import Frontier.SignedTrace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Crossing.Contact

/-- A function pairing nonpositively with an approximating sequence is
zero a.e. under a common square-integrable majorant. The measure need
not be finite, and measurability of the limit is a conclusion. -/
theorem ae_zero_of_nonpos_pairings {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f B : α → ℝ} {F : ℕ → α → ℝ}
    (hm : ∀ j, AEStronglyMeasurable (F j) μ)
    (hi : Integrable (fun x => B x * B x) μ)
    (hb : ∀ᵐ x ∂μ, ∀ j, ‖F j x‖ ≤ B x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hp : ∀ j, (∫ x, f x * F j x ∂μ) ≤ 0) :
    ∀ᵐ x ∂μ, f x = 0 := by
  have hf := aestronglyMeasurable_of_tendsto_ae atTop hm hl
  have hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ B x := by
    filter_upwards [hb,hl] with x hx ht
    exact le_of_tendsto ht.norm (Eventually.of_forall hx)
  have hprod (j : ℕ) : ∀ᵐ x ∂μ, ‖f x * F j x‖ ≤ B x * B x := by
    filter_upwards [hfb,hb] with x hx h
    rw [norm_mul]
    exact mul_le_mul hx (h j) (norm_nonneg _) ((norm_nonneg _).trans hx)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f x * F j x) atTop (𝓝 (f x * f x)) :=
    hl.mono fun x hx => tendsto_const_nhds.mul hx
  have hconv : Tendsto (fun j => ∫ x, f x * F j x ∂μ) atTop
      (𝓝 (∫ x, f x * f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x => B x * B x)
      (fun j => hf.mul (hm j)) hi hprod hlim
  have hfi : Integrable (fun x => f x * f x) μ := by
    refine hi.mono' (hf.mul hf) ?_
    filter_upwards [hfb] with x hx
    rw [norm_mul]
    exact mul_le_mul hx hx (norm_nonneg _) ((norm_nonneg _).trans hx)
  have hp' : 0 ≤ᵐ[μ] (fun x => f x * f x) := ae_of_all μ fun _ => mul_self_nonneg _
  have hz := le_antisymm (le_of_tendsto hconv (Eventually.of_forall hp))
    (integral_nonneg_of_ae hp')
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hp' hfi).mp hz] with x hx
  exact (mul_eq_zero.mp hx).elim id id

/-- Conditional Euler equation. The geometric input is the actual
first variation inequality for all globally concave continuous tests.
No measurability or boundedness of H is assumed. -/
theorem prescribed_of_concave_tests {n : ℕ} {K : Set (Model.X n)} {r : ℝ}
    (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r) (hs : InnerSpheres K r)
    {μ : Measure (Model.X n)} [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ frontier K)
    {g H : Model.X n → ℝ} {c : ℝ} (hg : Continuous g) (hgc : ConvexOn ℝ univ g)
    (hH : ∀ᵐ x ∂μ, Tendsto (fun s => signedTrace K s x) (𝓝[≠] (0:ℝ)) (𝓝 (H x)))
    (hvar : ∀ φ : Model.X n → ℝ, Continuous φ → ConcaveOn ℝ univ φ →
      0 ≤ ∫ x, (H x + g x - c) * φ x ∂μ) :
    ∀ᵐ x ∂μ, H x + g x = c := by
  let s : ℕ → ℝ := fun j => 1 / ((j:ℝ) + 1)
  have ht : Tendsto s atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
    exact Eventually.of_forall fun j => (show 0 < s j by unfold s; positivity).ne'
  let F (j : ℕ) := fun x => signedTrace K (s j) x + g x - c
  have hc (j) : Continuous (F j) :=
    ((continuous_signedTrace hn hk (s j)).add hg).sub continuous_const
  have hf (j) : ConvexOn ℝ univ (F j) :=
    ((signedTrace_convex hn hk (s j)).add hgc).sub (concaveOn_const c convex_univ)
  have hl : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (H x + g x - c)) := by
    filter_upwards [hH] with x hx
    exact ((hx.comp ht).add_const (g x)).sub tendsto_const_nhds
  obtain ⟨M,hM⟩ := hk.1.exists_bound_of_continuousOn hg.continuousOn
  let B := (n:ℝ) / r + M + ‖c‖
  have hb : ∀ᵐ x ∂μ, ∀ j, ‖F j x‖ ≤ B := by
    filter_upwards [hμ] with x hx
    intro j
    have htx := signedTrace_bound hn hk hr hs hx (s j)
    have htr : ‖signedTrace K (s j) x‖ ≤ (n:ℝ) / r := by
      rw [Real.norm_eq_abs,abs_of_nonneg htx.1]
      exact htx.2
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add htr (hM x (hk.1.isClosed.frontier_subset hx)))) le_rfl)
  have hp (j : ℕ) : (∫ x, (H x + g x - c) * F j x ∂μ) ≤ 0 := by
    have h := hvar (-(F j)) (hc j).neg (hf j).neg
    simp only [Pi.neg_apply,mul_neg,integral_neg,neg_nonneg] at h
    exact h
  have he := ae_zero_of_nonpos_pairings (μ := μ) (f := fun x => H x + g x - c)
    (B := fun _ => B) (F := F) (fun j => (hc j).aestronglyMeasurable)
    (integrable_const (B * B)) hb hl hp
  exact he.mono fun _ hx => sub_eq_zero.mp hx

end Crossing.Contact
end
