import Frontier.JetTarget

/-! Simultaneous local identification along a countable family of directions.
Form mixed entries using the polar identity for the actual Alexandrov field. -/
open Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex
variable {n : ℕ} {ψ : Model.X n → ℝ} {S E : Set (Model.X n)}

/-- For a countable list of directions (in particular frame vectors and
their pairwise sums), one exception set works for every component. -/
theorem countable_hessian_density (hc : ConvexOn ℝ S ψ)
    {H : Model.X n → Model.X n →L[ℝ] Model.X n}
    (hh : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (H y) y)
    {x : Model.X n} (hx : x ∈ interior S)
    {ι : Type*} [Countable ι] (b : ι → Model.X n) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ interior S ∧
      ∃ μ : ι → Measure (Model.X n),
        (∀ i, (μ i).Regular ∧
          DirectionalMeasureOn (ball x r) (gradient ψ) (b i) (b i) (μ i)) ∧
        ∀ᵐ y ∂volume.restrict E, y ∈ ball x r → ∀ i,
          ((μ i).rnDeriv volume y).toReal = inner ℝ (b i) (H y (b i)) := by
  obtain ⟨r,hr,hs,h⟩ := local_hessian_density hc hh hx
  choose μ hμ hm he using fun i => h (b i)
  refine ⟨r,hr,hs,μ,fun i => ⟨hμ i,hm i⟩,?_⟩
  filter_upwards [ae_all_iff.mpr he] with y hy
  exact fun hv i => hy i hv

/-- A mixed derivative, written as twice the symmetric component.
The signed combination is used on compactly supported tests, so even
for locally finite measures it need not be evaluated as infinity minus infinity. -/
theorem mixed_directional_test {V : Set (Model.X n)}
    {v w : Model.X n} {α β γ : Measure (Model.X n)}
    (h₁ : DirectionalMeasureOn V (gradient ψ) v v α)
    (h₂ : DirectionalMeasureOn V (gradient ψ) w w β)
    (h₃ : DirectionalMeasureOn V (gradient ψ) (v+w) (v+w) γ)
    {f : Model.X n → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ V) :
    (∫ y, f y ∂γ) - (∫ y, f y ∂α) - (∫ y, f y ∂β) =
      -∫ y, fderiv ℝ f y v * inner ℝ (gradient ψ y) w +
        fderiv ℝ f y w * inner ℝ (gradient ψ y) v := by
  obtain ⟨i₁,e₁⟩ := h₁ f hf hc hs
  obtain ⟨i₂,e₂⟩ := h₂ f hf hc hs
  obtain ⟨i₃,e₃⟩ := h₃ f hf hc hs
  have ii : Integrable (fun y => fderiv ℝ f y (v+w) * inner ℝ (gradient ψ y) (v+w)
      - fderiv ℝ f y v * inner ℝ (gradient ψ y) v) volume := i₃.sub i₁
  rw [e₃,e₁,e₂,show ∀ a b c : ℝ, -a - -b - -c = -(a-b-c) by intros; ring,
    ← integral_sub i₃ i₁,← integral_sub ii i₂]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [map_add,inner_add_right]
  ring

/-- A single countable system of diagonal and paired tests and one common
conull set identify every entry of the given field in this frame. -/
theorem frame_hessian_density (hc : ConvexOn ℝ S ψ)
    {H : Model.X n → Model.X n →L[ℝ] Model.X n}
    (hh : ∀ᵐ y ∂volume.restrict E, HessianAt ψ (H y) y)
    {x : Model.X n} (hx : x ∈ interior S)
    {ι : Type*} [Countable ι] (b : ι → Model.X n) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ interior S ∧
      ∃ (μ : ι → Measure (Model.X n)) (ν : ι → ι → Measure (Model.X n)),
        (∀ i, (μ i).Regular ∧
          DirectionalMeasureOn (ball x r) (gradient ψ) (b i) (b i) (μ i)) ∧
        (∀ i j, (ν i j).Regular ∧ DirectionalMeasureOn (ball x r) (gradient ψ)
          (b i + b j) (b i + b j) (ν i j)) ∧
        ∀ᵐ y ∂volume.restrict E, y ∈ ball x r → ∀ i j,
          ((ν i j).rnDeriv volume y).toReal - ((μ i).rnDeriv volume y).toReal -
            ((μ j).rnDeriv volume y).toReal = 2 * inner ℝ (b i) (H y (b j)) := by
  let a : ι ⊕ (ι × ι) → Model.X n :=
    Sum.elim b (fun p => b p.1 + b p.2)
  obtain ⟨r,hr,hs,ρ,hρ,he⟩ := countable_hessian_density hc hh hx a
  refine ⟨r,hr,hs,fun i => ρ (.inl i),fun i j => ρ (.inr (i,j)),
    fun i => hρ (.inl i),fun i j => hρ (.inr (i,j)),?_⟩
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
