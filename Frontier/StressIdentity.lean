module

public import Frontier.SmoothTrace

@[expose] public section

/-! R22, stress identity. Test fields are currently C². The actual Z only
needs to be Lipschitz on K. Two global geometric inputs are isolated:
a smooth extension of the unit normal and the usual divergence theorem. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian LiMath.Analysis
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {K : Set X} {N Z ξ : X → X} {f g β : X → ℝ}
    {δ C D M A Q s l : ℝ}

theorem normal_data_of_law (h : BoundaryLaw K f)
    (hN : ∀ y n, Outer K y n → N y = n) : NormalData K f N := by
  obtain ⟨N₀,h₀⟩ := h
  have he : ∀ y ∈ skin K, N y = N₀ y := by
    rintro y ⟨n,hn⟩
    exact (hN _ _ hn).trans (h₀ _ _ hn).1.symm
  intro y n hn
  obtain ⟨_,T,hT,htr,harc⟩ := h₀ _ _ hn
  refine ⟨hN _ _ hn,T,hT.congr he (he _ ⟨n,hn⟩),htr,?_⟩
  intro v hv
  obtain ⟨Y,V,a,h0,hv0,ha,hnear⟩ := harc v hv
  refine ⟨Y,V,a,h0,hv0,ha,?_⟩
  filter_upwards [hnear] with t ht
  rw [he _ ⟨_,ht.1⟩]
  exact ht

def pairing (Z ξ : X → X) (f : X → ℝ) (s : ℝ) (x : X) : ℝ :=
  LinearMap.trace ℝ X (stressTensor Z f s x * (fderiv ℝ ξ x).toLinearMap)

variable [MeasurableSpace X] [BorelSpace X] {μ σ : Measure X} [μ.IsAddHaarMeasure]

theorem reciprocal_integral_eq (hk : IsCompact K) (hc : Convex ℝ K)
    (hg : ContDiff ℝ 2 g) (hξ : ContDiff ℝ 2 ξ)
    (hz : ∃ L : ℝ≥0, LipschitzOnWith L Z K) (hgauss : GaussLaw K N μ σ) (s l : ℝ) :
    let f := fun x => l - g x
    IntegrableOn (pairing Z ξ f s) K μ ∧
    (∫ x in K, traceDiv (reciprocalField Z ξ f s) x ∂μ) =
      (∫ x in K, pairing Z ξ f s x ∂μ) - ∫ x in K, inner ℝ (gradient g x) (ξ x) ∂μ := by
  intro f
  have hf : ContDiff ℝ 2 f := contDiff_const.sub hg
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hD : ContDiff ℝ 1 (fderiv ℝ ξ) := hξ.fderiv_right le_rfl
  obtain ⟨_,hlξ⟩ := (hξ.of_le h12).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  obtain ⟨_,hlf⟩ := (hf.of_le h12).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  obtain ⟨_,hld⟩ := hD.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  obtain ⟨_,hlz⟩ := hz
  have hi := (hgauss _ (reciprocalField_lipschitzOnWith s hk hlz hlξ hlf hld)).1
  have hd := ae_diff_of_null_frontier hk.measurableSet (hc.addHaar_frontier μ) hlz
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right le_rfl
  have hj : IntegrableOn (fun x => inner ℝ (gradient g x) (ξ x)) K μ := by
    simp only [inner_gradient_left]
    exact (hg'.continuous.clm_apply hξ.continuous).continuousOn.integrableOn_compact hk

  have he : (fun x => traceDiv (reciprocalField Z ξ f s) x + inner ℝ (gradient g x) (ξ x))
      =ᵐ[μ.restrict K] pairing Z ξ f s := by
    filter_upwards [hd] with x hx
    rw [traceDiv_reciprocal s (Eventually.of_forall (hξ.differentiable (by decide)))
      (hD.differentiable (by decide) x) hx (hf.differentiable (by decide) x),
      inner_gradient_left,inner_gradient_left,
      ((hg.differentiable (by decide) x).hasFDerivAt.const_sub l).fderiv]
    simp [pairing, f]
  refine ⟨(hi.add hj).congr he,?_⟩
  rw [← integral_congr_ae he,integral_add hi hj,add_sub_cancel_right]

/-- The main integral estimate, with all constants independent of Dξ. -/
theorem stress_integral_smooth_test (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hn : NormalData K (fun x => l - g x) N)
    (hN : ContDiff ℝ 2 N) (ht : TraceControl K N Z β δ C D) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hσ : σ (skin K) < ∞) (hgauss : GaussLaw K N μ σ) (hs : |s| ≤ A * δ^2)
    (hm : ∀ x ∈ skin K, |l - g x| ≤ M) (hq : ∀ x ∈ skin K, ‖ξ x‖ ≤ Q)
    (hξ : ContDiff ℝ 2 ξ) (hg : ContDiff ℝ 2 g)
    (hz : ∃ L : ℝ≥0, LipschitzOnWith L Z K) :
    let f := fun x => l - g x
    IntegrableOn (pairing Z ξ f s) K μ ∧
    |(∫ x in K, pairing Z ξ f s x ∂μ) - ∫ x in K, inner ℝ (gradient g x) (ξ x) ∂μ| ≤
      (σ (skin K)).toReal * ((D+C*M+A) * δ^2 * Q) := by
  obtain ⟨hint,he⟩ := reciprocal_integral_eq hk hc hg hξ hz hgauss s l
  refine ⟨hint,?_⟩
  rw [← he]
  have hS : MeasurableSet (skin K) := by
    rw [skin_eq_frontier hk.isClosed hc hi]
    exact isClosed_frontier.measurableSet
  exact reciprocal_integral_bound hk hn hN ht hC hD hS hσ hgauss hs hm hq
    hξ (contDiff_const.sub hg) hz

/-- Both analytic conclusions for the regularized envelope. The same
supporting field and the same constants apply for every parameter. -/
theorem stress_of_atlas {a b : X} {c B ρ : ℝ}
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hatlas : BoundaryAtlas K (fun x => l - g x) c B ρ) (hg : ContDiff ℝ 2 g)
    (hN : ContDiff ℝ 2 N) (hn : ∀ y n, Outer K y n → N y = n)
    (hσ : σ (skin K) < ∞) (hgauss : GaussLaw K N μ σ) :
    let F := envelope K
    let L := 2 * chartCost X c B ρ
    let m := dist a b / 2
    let C := 1 / m^2
    let D := (1 + (L:ℝ)) / m^3
    let A := (L:ℝ) / m^3
    let f := fun x => l - g x
    ∃ (M : ℝ) (u : X → X), 0 ≤ M ∧ (∀ x ∈ K, |f x| ≤ M) ∧
      LipschitzOnWith L u K ∧ Supports F u K ∧
      ∀ δ : ℝ, 0 < δ →
        let Z := normal ∘ slope F u δ
        let s := A * δ^2
        TraceControl K N Z (boundaryFactor F u δ) δ C D ∧
        |(∫ x in K, traceDiv Z x ∂μ) - (σ (skin K)).toReal| ≤
          (σ (skin K)).toReal * (C * δ^2) ∧
        ∀ (ξ : X → X) (Q : ℝ), ContDiff ℝ 2 ξ → (∀ x ∈ K, ‖ξ x‖ ≤ Q) →
          IntegrableOn (pairing Z ξ f s) K μ ∧
          |(∫ x in K, pairing Z ξ f s x ∂μ) - ∫ x in K, inner ℝ (gradient g x) (ξ x) ∂μ| ≤
            (σ (skin K)).toReal * ((D+C*M+A) * δ^2 * Q) := by
  let _ : Nontrivial X := ⟨⟨a,b,hab⟩⟩
  intro F L m C D A f
  obtain ⟨hchart,hlaw⟩ := atlas_to_charts hatlas
  have hdata := normal_data_of_law hlaw hn
  have hsc := strict_of_support_gap hk.isClosed hc hi hatlas.1 hatlas.2.2.2.1
  obtain ⟨u,hl,hs⟩ := field_of_slope_bound hk hc hi (slope_of_charts hk hc hchart)
  have hm : 0 < m := half_pos (dist_pos.mpr hab)
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hS : MeasurableSet (skin K) := by
    rw [skin_eq_frontier hk.isClosed hc hi]
    exact isClosed_frontier.measurableSet
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn
    ((show Continuous f from continuous_const.sub hg.continuous).continuousOn)
  have hbound (x : X) (hx : x ∈ K) : |f x| ≤ |M| := by
    rw [← Real.norm_eq_abs]
    exact (hM _ hx).trans (le_abs_self M)
  refine ⟨|M|,u,abs_nonneg _,hbound,hl,hs,?_⟩
  intro δ hδ Z s
  have ht := trace_control hk hc hi hsc hdata hs hl ha hb hab hδ
  have hz := extension_lipschitz hk hs hl hδ
  refine ⟨ht,trace_mass hdata ht hS hσ hgauss hz,?_⟩
  intro ξ Q hξ hQ
  have hshift : |s| ≤ A * δ^2 := (abs_of_nonneg (mul_nonneg hA (sq_nonneg δ))).le
  exact stress_integral_smooth_test hk hc hi hdata hN ht hC hD hσ hgauss hshift
    (fun x hx => hbound x (hdata.outer hx).1) (fun x hx => hQ x (hdata.outer hx).1)
    hξ hg hz

end Crossing.Contact
end
