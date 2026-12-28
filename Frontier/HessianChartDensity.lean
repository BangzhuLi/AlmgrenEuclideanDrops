import Frontier.MixedIntegrable
import Frontier.CompactDirectional

/-! A single chart records actual mixed derivatives and their densities. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ φ f : Model.X n → ℝ} {S V E : Set (Model.X n)}
    {L : ℝ≥0} {μ : Measure (Model.X n)} {v w : Model.X n}

variable {H : Model.X n → Model.X n →L[ℝ] Model.X n}
    {ι : Type*} [Countable ι]

theorem directional_density_on (hc : ConvexOn ℝ S ψ)
    (hh : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (H y) y)
    (ho : IsOpen V) (hk : IsCompact (closure V)) (hi : closure V ⊆ interior S)
    (b : ι → Model.X n) :
    ∃ μ : ι → Measure (Model.X n),
      (∀ i, (μ i).Regular ∧ DirectionalMeasureOn V (gradient ψ) (b i) (b i) (μ i)) ∧
      ∀ᵐ y ∂volume.restrict E, y ∈ V → ∀ i,
        ((μ i).rnDeriv volume y).toReal = inner ℝ (b i) (H y (b i)) := by
  choose μ hμ hm using fun i => convex_directional_on hc ho hk hi (b i)
  refine ⟨μ,fun i => ⟨hμ i,hm i⟩,?_⟩
  have h (i : ι) : ∀ᵐ y ∂volume.restrict E, y ∈ V →
      ((μ i).rnDeriv volume y).toReal = inner ℝ (b i) (H y (b i)) := by
    let : (μ i).Regular := hμ i
    exact (hm i).density_on_target ho (subset_closure.trans hi) hc hh
  filter_upwards [ae_all_iff.mpr h] with y hy
  exact fun hv i => hy i hv

/-- Directions may be countable. Only one exceptional null set is required.
The mixed integral, and not just its symmetric sum, is identified. -/
def FrameDensityOn (V E : Set (Model.X n)) (ψ : Model.X n → ℝ)
    (H : Model.X n → Model.X n →L[ℝ] Model.X n) (b : ι → Model.X n) : Prop :=
  ∃ (μ : ι → Measure (Model.X n)) (ν : ι → ι → Measure (Model.X n)),
    (∀ i, (μ i).Regular ∧ DirectionalMeasureOn V (gradient ψ) (b i) (b i) (μ i)) ∧
    (∀ i j, (ν i j).Regular ∧ DirectionalMeasureOn V (gradient ψ)
        (b i + b j) (b i + b j) (ν i j)) ∧
    (∀ i j, ∀ f : Model.X n → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → tsupport f ⊆ V →
      Integrable (fun y => fderiv ℝ (fderiv ℝ f) y (b i) (b j) * ψ y) volume ∧
      ((∫ y, f y ∂ν i j) - (∫ y, f y ∂μ i) - (∫ y, f y ∂μ j)) / 2 =
        ∫ y, fderiv ℝ (fderiv ℝ f) y (b i) (b j) * ψ y) ∧
    ∀ᵐ y ∂volume.restrict E, y ∈ V → ∀ i j,
      (((ν i j).rnDeriv volume y).toReal - ((μ i).rnDeriv volume y).toReal -
        ((μ j).rnDeriv volume y).toReal) / 2 = inner ℝ (b i) (H y (b j))

theorem convex_frame_density_on (hc : ConvexOn ℝ S ψ)
    (hh : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (H y) y)
    (ho : IsOpen V) (hk : IsCompact (closure V)) (hi : closure V ⊆ interior S)
    (b : ι → Model.X n) :
    FrameDensityOn V E ψ H b := by
  let a : ι ⊕ (ι × ι) → Model.X n :=
    Sum.elim b (fun p => b p.1 + b p.2)
  obtain ⟨ρ,hρ,he⟩ := directional_density_on hc hh ho hk hi a
  refine ⟨fun i => ρ (.inl i),fun i j => ρ (.inr (i,j)),
    fun i => hρ (.inl i),fun i j => hρ (.inr (i,j)),?_,?_⟩
  · intro i j f hf hfc hs
    have hV := subset_closure.trans hi
    exact ⟨inner_hessian_test_integrable hc.locallyLipschitzOn_interior hf hfc
      (hs.trans hV) (b i) (b j),polarized_hessian_test hc.locallyLipschitzOn_interior hV
      (hρ (.inl i)).2 (hρ (.inl j)).2 (hρ (.inr (i,j))).2 hf hfc hs⟩
  filter_upwards [he,hh] with y hy hj
  intro hv i j
  rw [hy hv,hy hv,hy hv]
  simp only [a,Sum.elim_inl,Sum.elim_inr,map_add,inner_add_left,inner_add_right]
  have hsym : inner ℝ (b j) (H y (b i)) = inner ℝ (b i) (H y (b j)) :=
    (real_inner_comm _ _).trans (hj.2.2.2.1 (b i) (b j))
  rw [hsym]
  ring

end Crossing.Contact
end
