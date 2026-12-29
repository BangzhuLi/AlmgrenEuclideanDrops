module

public import Frontier.Pair
public import Frontier.Cycles
public import Frontier.Alexandrov
public import Frontier.SlopeData

@[expose] public section

/-! The fixed-regularization version of R22 §5 (also retained in R27).
H and U are Borel representatives of the Alexandrov Hessians. No statement
about the density of the distributional Hessian is encoded in this file. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal
noncomputable section
namespace Crossing.Jacobian
open Crossing.Alex
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {K E : Set X}
    {p u : X → X} {F s φ : X → ℝ} {δ c : ℝ} {L C R : ℝ≥0}

/-- The proposition stores outputs only. The derivative of p is the
ordinary Fréchet derivative almost everywhere on K. -/
structure TransportConclusion (μ : Measure X) (K E : Set X) (p : X → X)
    (φ Φ ψ : X → ℝ) (H U : X → X →L[ℝ] X) (C R : ℝ≥0) : Prop where
  source : (μ.restrict K).map p ≪ μ
  forward : ConvexOn ℝ univ Φ ∧ LipschitzWith R Φ
  backward : ConvexOn ℝ univ ψ ∧ LipschitzWith C ψ
  agrees : gradient Φ =ᵐ[(μ.restrict K).map p] gradient φ
  forward_push : ((μ.restrict K).map p).map (gradient Φ) = μ.restrict E
  backward_push : (μ.restrict E).map (gradient ψ) = (μ.restrict K).map p
  left : ∀ᵐ t ∂(μ.restrict K).map p, gradient ψ (gradient Φ t) = t
  right : ∀ᵐ y ∂μ.restrict E, gradient Φ (gradient ψ y) = y
  hessian : Measurable H ∧ ∀ᵐ t ∂μ, HessianAt Φ (H t) t
  inverse_hessian : Measurable U ∧ ∀ᵐ y ∂μ, HessianAt ψ (U y) y
  slope : ∀ᵐ x ∂μ.restrict K, HasFDerivWithinAt p (fderiv ℝ p x) K x ∧
    ∀ v : X, v ≠ 0 → 0 < inner ℝ ((fderiv ℝ p x) v) v
  push : (μ.restrict K).map (gradient Φ ∘ p) = μ.restrict E
  identities : ∀ᵐ x ∂μ.restrict K, gradient ψ (gradient Φ (p x)) = p x ∧
    ((H (p x)).comp (fderiv ℝ p x)).det = 1 ∧
    (U (gradient Φ (p x))).comp ((H (p x)).comp (fderiv ℝ p x)) = fderiv ℝ p x

/-- A support plane for F, regularized slope data and a *single* forward
convex-gradient push yield both Lipschitz potentials, both Hessians, and
the two Jacobian identities. Neither inverse nor expansibility is assumed. -/
theorem double_transport
    (hk : MeasurableSet K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (he : MeasurableSet E) (hR : ∀ y ∈ E, ‖y‖ ≤ R)
    (hF : ∀ x ∈ K, ∀ y ∈ K, F x + inner ℝ (u x) (y - x) ≤ F y)
    (hsq : ∀ x ∈ K, (s x)^2 = -2 * F x - ‖x‖^2 + δ^2)
    (hs : ∀ x ∈ K, 0 < s x) (hpos : 0 < c) (hb : ∀ x ∈ K, c * s x ≤ 1)
    (hp : ∀ x ∈ K, s x • p x = x + u x)
    (hl : LipschitzOnWith L p K) (hC : ∀ x ∈ K, ‖p x‖ ≤ C)
    (hφ : ConvexOn ℝ univ φ)
    (hpush : ((μ.restrict K).map p).map (gradient φ) = μ.restrict E) :
    ∃ Φ ψ : X → ℝ, ∃ H U : X → X →L[ℝ] X,
      TransportConclusion μ K E p φ Φ ψ H U C R := by
  obtain ⟨hi, hm, ha, hg⟩ := slope_data (μ := μ) (f := fun x => -s x - c / 2 * ‖x‖^2)
    hk hc hl hpos (roof_support hF hsq hs hb hp)
  have hP : ∀ᵐ t ∂(μ.restrict K).map p, ‖t‖ ≤ C := by
    apply (ae_map_iff hm (measurableSet_le measurable_norm measurable_const)).mpr
    exact (ae_restrict_mem hk).mono hC
  have hE : μ.restrict E ≪ μ := restrict_le_self.absolutelyContinuous
  obtain ⟨Φ, ψ, hΦ, hL, hψ, hL', heq, hfor, hback, hinv, hr⟩ :=
    pair_of_push (P := {t : X | ‖t‖ ≤ C}) ⟨0, by simp⟩ (fun _ h => h) hP
      hR (ae_restrict_mem he) (differentiable_ac μ ha) (differentiable_ac μ hE) hφ hpush
  obtain ⟨H, hH, hH'⟩ := ae_convex_hessian μ hΦ
  obtain ⟨U, hU, hU'⟩ := ae_convex_hessian μ hψ
  have hid := transport_identities (H := H) (U := U) (G := fderiv ℝ p) (V := {t | DifferentiableAt ℝ Φ t})
    (W := {y | DifferentiableAt ℝ ψ y}) (fun v => (innerSL ℝ v).toLinearMap)
    hk hc hint he hi hm (gradient_measurable Φ).aemeasurable hfor hinv hg
    ((hH'.filter_mono ha.ae_le).mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    ((hU'.filter_mono hE.ae_le).mono fun _ h => ⟨h.1, h.2.1⟩)

  exact ⟨Φ, ψ, H, U, ha, ⟨hΦ, hL⟩, ⟨hψ, hL'⟩, heq, hfor, hback, hinv, hr,
    ⟨hH, hH'⟩, ⟨hU, hU'⟩, hg, hid.1, hid.2⟩

/-- The same conclusions from a bounded cyclically monotone plan.
No potentials are among the inputs. The existence of the plan is separate. -/
theorem double_transport_of_plan
    (hk : MeasurableSet K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (he : MeasurableSet E) (hR : ∀ y ∈ E, ‖y‖ ≤ R)
    (hF : ∀ x ∈ K, ∀ y ∈ K, F x + inner ℝ (u x) (y - x) ≤ F y)
    (hsq : ∀ x ∈ K, (s x)^2 = -2 * F x - ‖x‖^2 + δ^2)
    (hs : ∀ x ∈ K, 0 < s x) (hpos : 0 < c) (hb : ∀ x ∈ K, c * s x ≤ 1)
    (hp : ∀ x ∈ K, s x • p x = x + u x)
    (hl : LipschitzOnWith L p K) (hC : ∀ x ∈ K, ‖p x‖ ≤ C)
    {π : Measure (X × X)} {Γ : Set (X × X)}
    (h₁ : π.map Prod.fst = (μ.restrict K).map p)
    (h₂ : π.map Prod.snd = μ.restrict E)
    (hn : Γ.Nonempty) (hcy : Crossing.Cycles.Cyclic Γ)
    (hbΓ : ∀ w ∈ Γ, ‖w.2‖ ≤ R) (hπ : ∀ᵐ w ∂π, w ∈ Γ) :
    ∃ φ Φ ψ : X → ℝ, ∃ H U : X → X →L[ℝ] X,
      ConvexOn ℝ univ φ ∧ LipschitzWith R φ ∧ (∀ᵐ w ∂π, gradient Φ w.1 = w.2) ∧
      TransportConclusion μ K E p φ Φ ψ H U C R := by
  have ha := (slope_data (μ := μ) (f := fun x => -s x - c / 2 * ‖x‖^2)
    hk hc hl hpos (roof_support hF hsq hs hb hp)).2.2.1
  obtain ⟨f, hf, hLf, hgraph, hpush⟩ :=
    Crossing.Cycles.forward_of_plan μ ha h₁ h₂ hn hcy hbΓ hπ
  obtain ⟨Φ, ψ, H, U, h⟩ :=
    double_transport hk hc hint he hR hF hsq hs hpos hb hp hl hC hf hpush
  refine ⟨f, Φ, ψ, H, U, hf, hLf, ?_, h⟩
  have heq := h.agrees
  rw [← h₁] at heq
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable heq, hgraph] with w hw hg
  exact hw.trans hg

end Crossing.Jacobian
