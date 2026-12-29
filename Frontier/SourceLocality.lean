module

public import Frontier.GapIdentity

@[expose] public section

/-! Invariance of the first moment gap under local changes of the potential
away from the source. No differentiability on the target is used. -/
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g f : Model.X n → ℝ}

theorem correlation_congr_source (hk : MeasurableSet K) (he : MeasurableSet E)
    (h : EqOn (gradient f) (gradient g) K) :
    Model.correlation f K E = Model.correlation g K E := by
  unfold Model.correlation
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  apply exists_congr
  intro π
  apply and_congr_right
  intro hπ
  have heq : ∫ z, inner ℝ (gradient f z.1) z.2 ∂π =
      ∫ z, inner ℝ (gradient g z.1) z.2 ∂π := by
    apply integral_congr_ae
    filter_upwards [coupling_ae_product hk he hπ] with z hz
    exact congrArg (fun v => inner ℝ v z.2) (h hz.1)
  rw [heq]

theorem gap_congr_source (hk : MeasurableSet K) (he : MeasurableSet E)
    (h : EqOn (gradient f) (gradient g) K) :
    Model.gap f K E = Model.gap g K E := by
  unfold Model.gap
  rw [correlation_congr_source hk he h, correlation_congr_source hk hk h]

/-- The new coercive potential agrees as a germ at each point of K.
No coercivity, boundedness below or smoothness is required of the old one. -/
theorem coercive_completion_on_compact (hg : ConvexOn ℝ univ g) (hk : IsCompact K) :
    ∃ f, Model.potential f ∧ (∀ x ∈ K, f =ᶠ[𝓝 x] g) ∧ EqOn (gradient f) (gradient g) K := by
  have hc : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  obtain ⟨B,hB⟩ := (hk.image (continuous_norm.sub hc)).bddAbove
  let w : Model.X n → ℝ := fun x => ‖x‖ - (B+1)
  let f : Model.X n → ℝ := fun x => max (g x) (w x)
  have hw : ConvexOn ℝ univ w :=
    convexOn_univ_norm.sub (concaveOn_const (B+1) convex_univ)
  have hfg : ∀ x ∈ K, f =ᶠ[𝓝 x] g := by
    intro x hx
    have hlt : w x < g x := by
      have hb : ‖x‖ - g x ≤ B := hB (mem_image_of_mem _ hx)
      unfold w
      linarith
    have cont : Continuous w := continuous_norm.sub continuous_const
    filter_upwards [(isOpen_lt cont hc).mem_nhds hlt] with y hy
    exact max_eq_left (show w y < g y from hy).le
  refine ⟨f,⟨hg.sup hw,?_⟩,hfg,?_⟩
  · intro C
    refine ⟨C + (B+1),fun x hx => le_trans ?_ (le_max_right _ _)⟩
    exact le_sub_iff_add_le.mpr hx
  · intro x hx
    unfold gradient
    rw [(hfg x hx).fderiv_eq]

end Crossing.Contact
end
