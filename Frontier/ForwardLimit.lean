module

public import Frontier.ForwardCost
public import Frontier.FatouBound

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {K : Set X} {F Z ξ : X → X} {f g : X → ℝ} {C L : ℝ≥0} {s Q l : ℝ}

/-- Forward bound for a fixed stress field. A.e. convergence of derivatives
is used only on the nonnegative part. No L¹ bound on their norms, no
uniform Lipschitz constants, and no derivative of the limit map are needed. -/
theorem forward_stress_limit {Y : ℕ → X → X} {y : X → X}
    {M : X → X →L[ℝ] X} {A B : ℝ}
    (hk : IsCompact K) (hc : Convex ℝ K) (hg : ContDiff ℝ 2 g)
    (hstress : ∀ (ξ : X → X) (T : ℝ) (J : ℝ≥0),
      LipschitzOnWith J ξ K → (∀ x ∈ K, ‖ξ x‖ ≤ T) →
      IntegrableOn (pairing Z ξ f s) K μ ∧
      |(∫ x in K, pairing Z ξ f s x ∂μ) - ∫ x in K, inner ℝ (gradient g x) (ξ x) ∂μ| ≤
        B * (A * T))
    (hl : ∀ j, ∃ J : ℝ≥0, LipschitzOnWith J (Y j) K)
    (hb : ∀ j x, x ∈ K → ‖Y j x - x‖ ≤ Q)
    (hn : ∀ j, ∀ᵐ x ∂μ.restrict K, 0 ≤ forwardWork Z f s x (fderiv ℝ (Y j) x))
    (ht : ∀ᵐ x ∂μ.restrict K, Tendsto (fun j => Y j x) atTop (𝓝 (y x)))
    (hd : ∀ᵐ x ∂μ.restrict K, Tendsto (fun j => fderiv ℝ (Y j) x) atTop (𝓝 (M x))) :
    IntegrableOn (fun x => inner ℝ (gradient g x) (y x - x)) K μ ∧
    IntegrableOn (fun x => forwardWork Z f s x (M x)) K μ ∧
    (∀ᵐ x ∂μ.restrict K, 0 ≤ forwardWork Z f s x (M x)) ∧
    (∫ x in K, forwardWork Z f s x (M x) - pairing Z id f s x ∂μ) - B * (A * Q) ≤
      (∫ x in K, inner ℝ (gradient g x) (y x - x) ∂μ) := by
  obtain ⟨hi,hdc⟩ := forward_cost_limit hk hg hl hb ht
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn (continuous_id (X := X)).continuousOn
  have hid : IntegrableOn (pairing Z id f s) K μ :=
    (hstress id R 1 LipschitzWith.id.lipschitzOnWith hR).1
  let P := fun (j : ℕ) (x : X) => forwardWork Z f s x (fderiv ℝ (Y j) x)
  let c := fun j => (∫ x in K, inner ℝ (gradient g x) (Y j x - x) ∂μ) +
    B * (A * Q) + ∫ x in K, pairing Z id f s x ∂μ
  have hp (j : ℕ) : IntegrableOn (P j) K μ ∧ (∫ x in K, P j x ∂μ) ≤ c j := by
    obtain ⟨J,hJ⟩ := hl j
    have hsub : LipschitzOnWith (J+1) (fun x => Y j x - x) K :=
      hJ.sub LipschitzWith.id.lipschitzOnWith
    obtain ⟨hv,hw⟩ := hstress _ Q _ hsub (hb j)
    have he := forwardWork_split (μ := μ) hk hc hJ Z f s
    refine ⟨(hv.add hid).congr he.symm,?_⟩
    unfold P c
    rw [integral_congr_ae he, integral_add hv hid]
    exact add_le_add_left (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) hw)) _
  have hw : ∀ᵐ x ∂μ.restrict K, Tendsto (fun j => P j x) atTop
      (𝓝 (forwardWork Z f s x (M x))) :=
    hd.mono fun x hx => ((forwardWork_continuous Z f s x).tendsto _).comp hx
  obtain ⟨hm,h0,hlim⟩ := integral_limit_le_of_nonneg_tendsto (fun j => (hp j).1) hn
    (fun j => (hp j).2) ((hdc.add_const _).add_const _) hw
  refine ⟨hi,hm,h0,?_⟩
  rw [integral_sub hm hid]
  exact sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr hlim)

end Crossing.Contact
end
