import Frontier.InteriorSlope
import Frontier.ClosedGradient

/-! The actual envelope slope at scale zero is onto from the interior.
A maximizer of the height plus a linear term cannot lie on the boundary
because the height grows at least as the square root along an inward ray. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology NNReal
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K : Set (Model.X n)} {u : Model.X n → Model.X n} {L : ℝ≥0}
    {x y : Model.X n} {t : ℝ}

/-- The squared envelope height is concave on the entire closed body. -/
theorem interior_height_gain (hk : Model.body K) (hx : x ∈ K) (hy : y ∈ K)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let s := height (envelope K) 0
    t * s x ^ 2 + (1-t) * s y ^ 2 ≤ s (t • x + (1-t) • y) ^ 2 := by
  intro s
  have hsq (v) (hv : v ∈ K) :
      s v ^ 2 = -2 * envelope K v - ‖v‖^2 + (0:ℝ)^2 :=
    Real.sq_sqrt (by nlinarith [envelope_le hk.1 _ hv])
  have h0 : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have h1 : t + (1-t) = 1 := by ring
  have hv := (envelope_convex hk.1 hk.2.1).2 hx hy ht h0 h1
  simp only [smul_eq_mul] at hv
  have htri := norm_add_le (t • x) ((1-t) • y)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht,Real.norm_of_nonneg h0] at htri
  have hn := pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [hsq x hx,hsq y hy,hsq _ (hk.2.1 hx hy ht h0 h1)]
  nlinarith only [hv,hn,mul_nonneg (mul_nonneg ht h0) (sq_nonneg (‖x‖-‖y‖))]

/-- An affine upper support to the height cannot touch a zero of the height. -/
theorem interior_height_minimum (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) {z : Model.X n} (hy : y ∈ K)
    (hmin : IsMinOn (fun w => -height (envelope K) 0 w - inner ℝ z w) K y) :
    y ∈ interior K := by
  by_contra h
  let s := height (envelope K) 0
  have hfront := envelope_on_frontier hk.1 hc (show y ∈ frontier K from ⟨subset_closure hy,h⟩)
  have hy0 : s y = 0 := by
    unfold s height
    rw [hfront,obstacle,show -2 * (-(‖y‖^2) / 2) - ‖y‖^2 + (0:ℝ)^2 = 0 by ring,
      Real.sqrt_zero]
  obtain ⟨x,hx⟩ := hk.2.2
  have hs : 0 < s x := (interior_height_data hn hk hu hl).1 _ hx
  let B := inner ℝ z y - inner ℝ z x
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, s x ^ 2 ≤ t * B ^ 2 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t ht ht'
    have ht0 : 0 < t := ht
    have ht1 : t < 1 := ht'
    have hm := hmin (hk.2.1 (interior_subset hx) hy ht0.le
      (sub_nonneg.mpr ht1.le) (by ring))
    change -s y - inner ℝ z y ≤ -s (t • x + (1-t) • y) - inner ℝ z (t • x + (1-t) • y) at hm
    rw [hy0,inner_add_right,real_inner_smul_right,real_inner_smul_right] at hm
    have hle : s (t • x + (1-t) • y) ≤ t * B := by unfold B; linarith only [hm]
    have hlower := interior_height_gain hk (interior_subset hx) hy ht0.le ht1.le
    have hupper := pow_le_pow_left₀ (show 0 ≤ s (t • x + (1-t) • y) from Real.sqrt_nonneg _) hle 2
    apply (mul_le_mul_iff_right₀ ht0).mp
    change t * s x ^ 2 + (1-t) * s y ^ 2 ≤ s (t • x + (1-t) • y) ^ 2 at hlower
    rw [hy0] at hlower
    nlinarith only [hlower,hupper]
  have ht : Tendsto (fun t : ℝ => t * B^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const (B^2)
  exact (pow_pos hs 2).not_ge (ge_of_tendsto ht hsmall)

theorem interior_slope_surjective (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (hc : StrictConvex ℝ K) (z : Model.X n) :
    ∃ y ∈ interior K, slope (envelope K) u 0 y = z := by
  let s := height (envelope K) 0
  let p := slope (envelope K) u 0
  let J := fun x => -s x - inner ℝ z x
  have hF : ContinuousOn (envelope K) K :=
    fun _ hx => (gradient_within_of_support hu hl.continuousOn hx).hasFDerivWithinAt.continuousWithinAt
  have hs : ContinuousOn s K :=
    (((continuousOn_const.mul hF).sub (continuousOn_id.norm.pow 2)).add continuousOn_const).sqrt
  have hJ : ContinuousOn J K := hs.neg.sub (continuousOn_const.inner continuousOn_id)
  obtain ⟨y,hy,hmin⟩ := hk.1.exists_isMinOn (hk.2.2.mono interior_subset) hJ
  have hi := interior_height_minimum hn hk hu hl hc hy (z := z) hmin
  have hloc : IsLocalMin J y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with w hw
    exact hmin hw
  have hg := (interior_height_data hn hk hu hl).2.2.2.2 _ hi
  have hd : HasFDerivAt J (innerSL ℝ (p y) - innerSL ℝ z) y :=
    hg.hasFDerivAt.sub (innerSL ℝ z).hasFDerivAt
  have he := sub_eq_zero.mp (hloc.hasFDerivAt_eq_zero hd)
  exact ⟨y,hi,(InnerProductSpace.toDual ℝ (Model.X n)).injective he⟩

end Crossing.Contact
end
