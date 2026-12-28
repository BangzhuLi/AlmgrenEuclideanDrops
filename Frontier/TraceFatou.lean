import Frontier.TraceMass
import Frontier.TraceMollExchange

/-! Pointwise limits of averaging kernels in the inverse perimeter test. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : Set (Model.X n)} {x w : Model.X n} {r δ ε L : ℝ}
    {k : Model.X n → ℝ}

variable {ζ : Model.X n → ℝ} {m τ : Measure (Model.X n)} {S Ω : Set (Model.X n)}
    {s : ℕ → ℝ} {G : Model.X n → ℝ≥0∞} {a : Model.X n → ℝ}

/-- Pointwise Fatou retains the lower-dimensional component with its
actual half coefficient; the absolutely continuous part is not dropped. -/
theorem kernel_split_liminf (hn : 1 ≤ n) (he : Model.finitePerimeter E)
    (hv : volume E ≠ ⊤) (hΩ : ∀ᵐ x ∂volume.restrict E, x ∈ Ω)
    (ha : Measurable a)
    (hdec : m = τ + (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (a x)))
    (hk : Continuous k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hev : ∀ z, k (-z) = k z) (hm : ∫ z, k z = 1)
    (hζ : Continuous ζ) (hz : ∀ x, 0 ≤ ζ x) (hs' : ∀ x ∈ S, ζ x = 1)
    (hr : Tendsto s atTop (𝓝[>] 0)) :
    τ (S ∩ volumeDensityOne E) + (1/2 : ℝ≥0∞) * τ (S ∩ reducedBoundary E) +
      (∫⁻ y in E, ENNReal.ofReal (ζ y * a y)) ≤
        liminf (fun i => ∫⁻ x, ENNReal.ofReal (∫ y in E, ζ y * localKernel k x (s i) y) ∂m)
          atTop := by
  let D := fun (i : ℕ) x => ENNReal.ofReal (∫ y in E, ζ y * localKernel k x (s i) y)
  have hd : ∀ i, Measurable (D i) := fun i => measurable_weight_kernel_ofReal hk hζ E (s i)
  let F := fun x => liminf (fun i => D i x) atTop
  have hF : Measurable F := Measurable.liminf hd
  have h1 (x) (hx : x ∈ volumeDensityOne E) : F x = ENNReal.ofReal (ζ x) := by
    have h := localKernel_weight_limit hζ hk hs hp hm (density_one_kernel he.1 hx hk hs hm)
    rw [mul_one] at h
    exact (ENNReal.tendsto_ofReal (h.comp hr)).liminf_eq
  have h2 (x) (hx : x ∈ S ∩ reducedBoundary E) : F x = 1/2 := by
    have h := localKernel_weight_limit hζ hk hs hp hm
      (reduced_kernel_half hn he hv hx.2 hk hs hp hev hm)
    rw [hs' x hx.1,one_mul] at h
    have ht := (ENNReal.tendsto_ofReal (h.comp hr)).liminf_eq
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] at ht
    exact ht
  refine le_trans ?_ (lintegral_liminf_le (μ := m) (u := atTop) hd)
  change _ ≤ ∫⁻ x, F x ∂m
  rw [hdec,lintegral_add_measure]
  refine add_le_add (two_trace_masses_le ((perimeterMeasure_normal hn he hv).borel he)
    hF ?_ h2) (weighted_trace_ac_le hΩ ha hz hF h1)
  intro x hx
  rw [h1 x hx.2,hs' x hx.1,ENNReal.ofReal_one]

end Crossing.Contact
end
