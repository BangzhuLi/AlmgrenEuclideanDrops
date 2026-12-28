import Frontier.PairedInverseCap

/-! Truncating the forward potential by retaining all supporting
planes of norm at most the cap. No finiteness of a global conjugate
or boundedness of the transport target is needed. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Alex Crossing.Jacobian OAI.WeakMTWTransport
variable {n : ℕ} {φ : Model.X n → ℝ} {H : Model.X n → Model.X n →L[ℝ] Model.X n}

/-- A bounded-slope convex potential retaining the original differential
wherever its norm is small. -/
theorem forward_support_cap (hφ : ConvexOn ℝ univ φ) (C : ℝ≥0) :
    ∃ Φ : Model.X n → ℝ, ConvexOn ℝ univ Φ ∧ LipschitzWith C Φ ∧
      ∀ x, DifferentiableAt ℝ φ x → ‖gradient φ x‖ ≤ C →
        IsSubgradientOn Φ univ x (gradient φ x) := by
  let P := {x | DifferentiableAt ℝ φ x ∧ ‖gradient φ x‖ ≤ C}
  by_cases hn : P.Nonempty
  · let : Nonempty P := hn.to_subtype
    let L (u : P) (y : Model.X n) := φ u + inner ℝ (gradient φ u) (y-u)
    have hle (u : P) (y) : L u y ≤ φ y :=
      ConvexProximal.gradient_subgradient hφ u.2.1.hasFDerivAt y (mem_univ _)
    have hbd (y) : BddAbove (range fun u : P => L u y) := by
      refine ⟨φ y,?_⟩
      rintro _ ⟨u,rfl⟩
      exact hle u y
    let Φ (y : Model.X n) := ⨆ u : P, L u y
    have hbelow (u : P) (y) : L u y ≤ Φ y := le_ciSup (hbd y) u
    refine ⟨Φ,⟨convex_univ,?_⟩,?_,?_⟩
    · intro y _ z _ s t hs ht hst
      refine ciSup_le fun u => ?_
      simp only [smul_eq_mul]
      calc
        L u (s • y + t • z) = s * L u y + t * L u z := by
          unfold L
          rw [inner_sub_right,inner_add_right, real_inner_smul_right, real_inner_smul_right,
            inner_sub_right,inner_sub_right]
          linarith only [congrArg (fun r : ℝ => r * (φ u - inner ℝ (gradient φ u) u)) hst]
        _ ≤ s * Φ y + t * Φ z := add_le_add
          (mul_le_mul_of_nonneg_left (hbelow u y) hs) (mul_le_mul_of_nonneg_left (hbelow u z) ht)
    · apply LipschitzWith.of_le_add_mul C
      intro y z
      refine ciSup_le fun u => le_trans ?_ (add_le_add (hbelow u z) le_rfl)
      have hi : inner ℝ (gradient φ u) (y-z) ≤ C * ‖y-z‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right u.2.2 (norm_nonneg _))
      rw [inner_sub_right] at hi
      unfold L
      rw [dist_eq_norm,inner_sub_right,inner_sub_right]
      linarith only [hi]
    · intro x hx hx' y _
      exact (add_le_add (show Φ x ≤ φ x from ciSup_le fun v => hle v x) le_rfl).trans
        (hbelow ⟨x,hx,hx'⟩ y)
  · refine ⟨fun _ => 0, convexOn_const 0 convex_univ, ?_, ?_⟩
    · apply LipschitzWith.of_le_add_mul C
      intro y z
      exact le_add_of_nonneg_right (mul_nonneg C.coe_nonneg dist_nonneg)
    · intro x hx hx'
      exact (hn ⟨x,hx,hx'⟩).elim

/-- The cap can only decrease the gradient norm. It preserves the original
Alexandrov representative on the retained set even if the latter has
empty interior. -/
theorem forward_hessian_cap (hφ : ConvexOn ℝ univ φ)
    (hH : ∀ᵐ x ∂volume, HessianAt φ (H x) x) (C : ℝ≥0) :
    ∃ (Φ : Model.X n → ℝ) (A : Model.X n → Model.X n →L[ℝ] Model.X n),
      ConvexOn ℝ univ Φ ∧ LipschitzWith C Φ ∧ Measurable A ∧
      (∀ᵐ x ∂volume, HessianAt Φ (A x) x) ∧
      ∀ᵐ x ∂volume, ‖gradient Φ x‖ ≤ ‖gradient φ x‖ ∧
        (‖gradient φ x‖ ≤ C → gradient Φ x = gradient φ x ∧ A x = H x) := by
  obtain ⟨Φ,hΦ,hL,hs⟩ := forward_support_cap hφ C
  obtain ⟨A,hA,ha⟩ := ae_convex_hessian volume hΦ
  refine ⟨Φ,A,hΦ,hL,hA,ha,?_⟩
  obtain ⟨S,hS,_,hfull,hgood⟩ := core_of_ae (μ := volume) MeasurableSet.univ
    (by simpa only [restrict_univ] using hH.and ha :
      ∀ᵐ x ∂volume.restrict univ, HessianAt φ (H x) x ∧ HessianAt Φ (A x) x)
  let D := S ∩ {x | ‖gradient φ x‖ ≤ C}
  have hD : MeasurableSet D :=
    hS.inter (measurableSet_le (gradient_measurable φ).norm measurable_const)
  have heq (x) (hx : x ∈ D) : gradient Φ x = gradient φ x :=
    gradient_eq_of_support (hgood x hx.1).2.1 (hs x (hgood x hx.1).1.1 hx.2)
  have h₁ (x) (hx : x ∈ D) : HasFDerivWithinAt (gradient Φ) (A x) D x :=
    (hgood x hx.1).2.2.1.mono fun _ hz => (hgood _ hz.1).2.1
  have h₂ (x) (hx : x ∈ D) : HasFDerivWithinAt (gradient Φ) (H x) D x := by
    have h : HasFDerivWithinAt (gradient φ) (H x) D x :=
      (hgood x hx.1).1.2.1.mono fun _ hz => (hgood _ hz.1).1.1
    exact h.congr (fun _ hz => heq _ hz) (heq x hx)
  have hu := ae_equal_relative_derivatives volume hD h₁ h₂
  have hfull' : ∀ᵐ x ∂volume, x ∈ S := by
    have h := ae_restrict_mem (μ := volume) hS
    rwa [restrict_congr_set hfull,restrict_univ] at h
  filter_upwards [hfull',(ae_restrict_iff' hD).mp hu] with x hx hu'
  by_cases h : ‖gradient φ x‖ ≤ C
  · have hxd : x ∈ D := ⟨hx,h⟩
    exact ⟨(congrArg norm (heq _ hxd)).le, fun _ => ⟨heq _ hxd,hu' hxd⟩⟩
  · have hb : ‖gradient Φ x‖ ≤ C := gradient_norm_le_lip hL x
    exact ⟨hb.trans (lt_of_not_ge h).le,fun hc => (h hc).elim⟩

end Crossing.Contact
end
