import Frontier.ChartAmbient
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal Topology
namespace LiMath.Measure.FlatHausdorff
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {S : Set X} {p : X → V} {d : ℕ} {a : ℝ}

variable [SecondCountableTopology X] [HasBesicovitchCovering X] {U : Set X}

/-- A measurable set covered up to a null set by countably many compact
charts of arbitrarily small distortion has Euclidean closed-ball density
almost everywhere. No chart need be contained in the measured set. -/
theorem ae_density_of_chart_covers (hd : Module.finrank ℝ V = d)
    (hu : MeasurableSet U)
    [IsFiniteMeasure ((ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict U)]
    (hc : ∀ a : ℝ, 0 < a → a < 1 → ∃ C : Set (Set X), C.Countable ∧
      (∀ᵐ x ∂(ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict U, x ∈ ⋃₀ C) ∧
      ∀ S ∈ C, IsCompact S ∧ ∃ p : X → V, LipschitzOnWith 1 p S ∧
        ∀ x ∈ S, ∀ y ∈ S, a * dist x y ≤ dist (p x) (p y)) :
    ∀ᵐ x ∂(ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict U,
      Tendsto (fun r : ℝ =>
        ((ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict U).real
          (closedBall x r) / r ^ d) (𝓝[>] 0) (𝓝 (volume.real (closedBall (0 : V) 1))) := by
  let ν := (ENNReal.ofReal (factor d) • hausdorffMeasure (d : ℝ)).restrict U
  let W := volume.real (closedBall (0 : V) 1)
  let F := fun (x : X) (r : ℝ) => ν.real (closedBall x r) / r ^ d
  let u := fun k : ℕ => 1 - (1 / ((k : ℝ)+1)) / 2
  have ht : Tendsto u atTop (𝓝 1) := by
    have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [u] using (t.div_const 2).const_sub 1
  have hdens : ∀ᵐ x ∂ν, ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      W * (u k)^d - ε ≤ F x r ∧ F x r ≤ W * (u k)⁻¹ ^ d + ε := by
    rw [ae_all_iff]
    intro k
    have ha : 0 < u k := by
      have h : 1 / ((k : ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
      unfold u
      linarith
    have hb : u k < 1 := sub_lt_self _ (by positivity)
    obtain ⟨C,hC,hmem,hs⟩ := hc (u k) ha hb
    change ∀ᵐ x ∂ν, x ∈ ⋃₀ C at hmem
    rw [← Measure.restrict_eq_self_of_ae_mem hmem, sUnion_eq_biUnion]
    apply (ae_restrict_biUnion_iff (fun S => S) hC _).mpr
    intro S hSC
    obtain ⟨hcomp,p,hp,hl⟩ := hs S hSC
    exact chart_ae_ambient_density_bounds hd hcomp hp ha hl hu
  have hL : Tendsto (fun k => W * (u k)^d) atTop (𝓝 W) := by
    simpa using (ht.pow d).const_mul W
  have hR : Tendsto (fun k => W * (u k)⁻¹ ^ d) atTop (𝓝 W) := by
    simpa using ((ht.inv₀ one_ne_zero).pow d).const_mul W
  filter_upwards [hdens] with x hx
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨k,hk⟩ := (hL.eventually_const_lt hb).exists
    let e := (W * (u k)^d - b) / 2
    have he : 0 < e := half_pos (sub_pos.mpr hk)
    filter_upwards [hx k e he] with r hr
    exact lt_of_lt_of_le (by unfold e; linarith) hr.1
  · intro b hb
    obtain ⟨k,hk⟩ := (hR.eventually_lt_const hb).exists
    let e := (b - W * (u k)⁻¹ ^ d) / 2
    have he : 0 < e := half_pos (sub_pos.mpr hk)
    filter_upwards [hx k e he] with r hr
    exact lt_of_le_of_lt hr.2 (by unfold e; linarith)

end LiMath.Measure.FlatHausdorff
