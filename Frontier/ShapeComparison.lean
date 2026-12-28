import Frontier.EuclideanComparison

/-! R22/R37 comparison with the projected trace of the derivative of
the outward unit normal, as in the shape operator convention. -/
open Set MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {a : ℝ}

/-- R22 Theorem 2 with explicit local defining functions and marginals.
The curvature is the trace of the shape operator with the outer sign. -/
theorem comparison_from_shape_operator (hn : 2 ≤ n)
    (hg : ContDiff ℝ ∞ g) (hc : ConvexOn ℝ univ g)
    (hk : IsCompact K) (hcv : Convex ℝ K) (hi : (interior K).Nonempty)
    (hs : ∀ p ∈ frontier K, ∃ U : Set (Model.X n), ∃ φ : Model.X n → ℝ,
      IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ φ U ∧ φ p = 0 ∧
      (∀ y ∈ U, (y ∈ K ↔ φ y ≤ 0) ∧ gradient φ y ≠ 0) ∧
      (∀ w : Model.X n, w ≠ 0 → inner ℝ (Model.normal φ p) w = 0 →
        0 < inner ℝ (fderiv ℝ (Model.normal φ) p w) w) ∧
      LinearMap.trace ℝ (Model.X n)
        ((fderiv ℝ (Model.normal φ) p).toLinearMap * P (Model.normal φ p)) + g p = a)
    (he : Bornology.IsBounded E) (hE : MeasurableSet E) (hp : Model.perimeter E < ⊤)
    (hm : volume E = volume K) :
    ∃ π : Measure (Model.X n × Model.X n), IsFiniteMeasure π ∧
      π.map Prod.fst = volume.restrict K ∧ π.map Prod.snd = volume.restrict E ∧
      Integrable (fun z => inner ℝ (gradient g z.1) (z.2 - z.1)) π ∧
      0 ≤ (Model.perimeter E).toReal - (Model.perimeter K).toReal +
        ∫ z, inner ℝ (gradient g z.1) (z.2 - z.1) ∂π := by
  refine comparison_from_one_stationary_body (a := a) hn hg hc hk hcv hi ?_ he hE hp hm
  intro p hP
  obtain ⟨U,φ,hU,hu,hφ,hz,hr,hpos,htrace⟩ := hs p hP
  have h₂ : ContDiffAt ℝ 2 φ p := (hφ.contDiffAt (hU.mem_nhds hu)).of_le (by norm_num)
  rw [trace_normal_eq_divField h₂ (hr p hu).2] at htrace
  exact ⟨U,φ,hU,hu,hφ,hz,hr,hpos,htrace⟩

end Crossing.Contact
end
