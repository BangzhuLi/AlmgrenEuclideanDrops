module

public import Frontier.HeavyContact
public import Frontier.ChordEstimate
public import Frontier.RayChart
public import Frontier.RayTest
public import Frontier.WeightedVelocity
public import Frontier.UpperTests
public import Frontier.SlopeRegularity

@[expose] public section

/-! Geometry-to-envelope estimate. No support, optimality, derivative of the
envelope, or uniformity of the moving radii is assumed in ChartData. -/
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {K : Set X} {c B ρ : ℝ}

def ChartData (K : Set X) (c B ρ : ℝ) : Prop :=
  0 < c ∧ 0 ≤ B ∧ 0 < ρ ∧
  (∀ p n, Outer K p n → ∀ y ∈ K, c * ‖y-p‖^2 ≤ inner ℝ n (p-y)) ∧
  ∃ N : X → X, ∀ y n, Outer K y n →
    N y = n ∧ (∃ D : X →L[ℝ] X, HasFDerivWithinAt N D (skin K) y ∧ ‖D‖ ≤ B) ∧
    (∀ v, inner ℝ n v = 0 → Arc K N y v) ∧
    (∀ z ∈ skin K, z ≠ y → RayChart K N y z) ∧
    (∀ z ∈ skin K, ‖z-y‖ ≤ ρ → ChordPath K N y z B)

def chartCost (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (c B ρ : ℝ) : ℝ≥0 :=
  let H := 1 / (2*c)
  Real.toNNReal (((Module.finrank ℝ X : ℝ)+1) * (H*B + 4 * H^2 * chordCost H B ρ))

variable [Nontrivial X]

theorem chart_upper_test (hk : IsCompact K) (hc : Convex ℝ K)
    (hgeo : ChartData K c B ρ) (x : X) (hi : x ∈ interior K) (w : X) :
    ∃ (g d : ℝ → ℝ) (a : ℝ), g 0 = envelope K x ∧
      (∀ᶠ t in 𝓝 (0:ℝ), envelope K (x + t • w) ≤ g t ∧ HasDerivAt g (d t) t) ∧
      HasDerivAt d a 0 ∧ a ≤ 2 * (chartCost X c B ρ : ℝ) * ‖w‖^2 := by
  obtain ⟨hc₀,hB,hρ,hun,N,hN⟩ := hgeo
  obtain ⟨u,hu⟩ := envelope_support hk hc hi
  let R := radius (envelope K) (fun _ => u) x
  let H := 1 / (2*c)
  obtain ⟨hr,hencl,k,wt,p,ν,_,hw,h1,_,hbar,_,_,heq,hn,hpr,hnorm,hchord,i,j,hbig,hij⟩ :=
    heavy_contact hk hc hi hu
  have hR : R ≤ H := envelope_radius_le hk hc hi hu hc₀ hun
  have hH : 0 < H := lt_of_lt_of_le hr hR
  obtain ⟨hNi,⟨D,hD,hDb⟩,harc,hray,hpath⟩ := hN _ _ (hn i)
  have hj : p j ∈ skin K := ⟨_,hn j⟩
  obtain ⟨Y,V,a,r,s,b,hy,hr₀,ha,hb,hnear⟩ := hray _ hj hij.symm _ (hw i) w
  have h0 := hnear.self_of_nhds
  have hkin := ray_velocity hy hr₀ h0.2.1 h0.2.2.1 (hnear.mono fun _ h => h.2.2.2)
  have ht := outer_tangent h0.1 (hnear.mono fun _ h => h.1.1) h0.2.1
  rw [hy] at ht
  have hsph : p i + u = R • N (p i) := by rw [hNi]; exact hpr i
  have hunit : ‖N (p i)‖ = 1 := by rw [hNi]; exact (hn i).2.1
  have hch : 2*R*inner ℝ (N (p i)) (p j-p i) = -(‖p j-p i‖^2) := by
    rw [hNi]; exact hchord i j
  rw [← hNi] at harc
  have h4 := all_chords_fourth (hpath _ hj) hD hDb hunit hencl hsph
    (hnorm i) (hnorm j) hr hR hρ
  have hM : 0 ≤ chordCost H B ρ := by unfold chordCost; positivity
  have hest := weighted_velocity hunit (sub_ne_zero.mpr hij.symm) ht hkin hch hr hR
    (by positivity) hbig hM (bend_nonneg hD harc hencl hsph (hnorm i))
    (bend_upper hunit hDb hr hR) h4
  have hupper := moving_ray_upper hk hc (interior_subset hi) wt p hw h1 (fun l => (hn l).1)
    hbar heq i j (fun h => hij (congrArg p h)) hr₀ h0.2.2.1.continuousAt
    (Y := Y) (w := w) (hnear.mono fun _ h => ⟨h.1.1,h.2.2.2⟩)
  obtain ⟨d,hfirst,hsecond⟩ := ray_test_jet (e := envelope K x) (m := inner ℝ u w)
    (Y := Y) (r := r) (N := N) (D := D) (by rwa [hy]) hencl
    (by rw [hy]; exact hsph) (by rw [hy]; exact hnorm i) ha hb
    (hnear.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  refine ⟨fun t => envelope K x + t * inner ℝ u w + r t * ballGap R u (Y t),
    d, _, ?_, hupper.and hfirst, hsecond, ?_⟩
  · simp [ballGap,hy,hnorm i,R]
  · rw [hr₀]
    exact hest.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.le_coe_toNNReal _) (by norm_num)) (sq_nonneg _))

theorem slope_of_charts (hk : IsCompact K) (hc : Convex ℝ K) (hgeo : ChartData K c B ρ) :
    SlopeBound K (2 * chartCost X c B ρ) :=
  slope_of_quadratic hk hc (quadratic_of_tests hk hc (chart_upper_test hk hc hgeo))

end Crossing.Contact
end
