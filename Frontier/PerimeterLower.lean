import Frontier.PhaseDensity

/-! A lower perimeter density at every reduced point follows from the
two phase densities and the local translation loss. -/
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {E : Set (Model.X n)} {x : Model.X n} {r : ℝ}

/-- The two phase volumes on the quarter-ball give an explicit local
lower bound for the variation in the original ball. -/
theorem local_phase_product (hv : volume E ≠ ⊤) (he : Model.finitePerimeter E)
    {μ : Measure (Model.X n)} (hμ : IsPerimeterMeasure E μ) (hr : 0 < r) :
    volume.real (E ∩ ball x (r/4)) * volume.real (Eᶜ ∩ ball x (r/4)) ≤
      volume.real (ball (0 : Model.X n) (r/2)) * (r/2 * μ.real (ball x r)) := by
  apply local_phase_loss hv he hμ (Or.inl rfl) (half_pos hr) (by linarith)
  intro y hy
  apply measureReal_mono _ (ne_top_of_le_ne_top measure_ball_ne_top (measure_mono inter_subset_right))
  intro z hz
  exact ⟨hz.1,mem_ball.mpr (by
    linarith [dist_triangle z x y,mem_ball.mp hz.2,mem_ball.mp hy,dist_comm y x])⟩

theorem perimeter_lower_density (hn : 1 ≤ n) :
    ∃ b : ℝ, 0 < b ∧ ∀ {E : Set (Model.X n)}, Model.finitePerimeter E → volume E ≠ ⊤ →
      ∀ x ∈ reducedBoundary E, ∀ᶠ r in 𝓝[>] (0:ℝ),
        b * r^(n-1) ≤ (perimeterMeasure E).real (ball x r) := by
  obtain ⟨c,hc,hg⟩ := phase_volume_density hn
  let ω := volume.real (ball (0 : Model.X n) 1)
  have hw : 0 < ω := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Model.X n) zero_lt_one).ne' measure_ball_ne_top
  let p := c * (1/4)^n
  let q := (1/2)^n * ω * (1/2)
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  refine ⟨p^2/q,by positivity,?_⟩
  intro E he hv x hx
  obtain ⟨R,hR,h⟩ := hg he hv x hx
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hr₀ : 0 < r := hr.1
  have hr₁ : r/4 < R := by linarith [hr.2]
  have h₁ := h _ (by positivity) hr₁ E (by simp)
  have h₂ := h _ (by positivity) hr₁ Eᶜ (by simp)
  have h₃ := local_phase_product (x := x) hv he
    (isPerimeterNormal_outerNormal hn he hv).localMass hr₀
  have h₄ := (mul_le_mul h₁.le h₂.le (by positivity) measureReal_nonneg).trans h₃
  rw [volume_ball_power hn 0 (half_pos hr₀)] at h₄
  have heq : p^2 * r^(n-1) * (r^n*r) = c*(r/4)^n * (c*(r/4)^n) := by
    have hpow : r^(n-1)*r = r^n := by rw [← pow_succ,Nat.sub_add_cancel hn]
    calc
      _ = p^2 * (r^(n-1)*r) * r^n := by ring
      _ = _ := by rw [hpow]; unfold p; ring
  rw [div_mul_eq_mul_div,div_le_iff₀ hq]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r^n*r)
  rw [heq]
  refine h₄.trans_eq ?_
  unfold q ω
  ring

end Crossing.Contact
end
