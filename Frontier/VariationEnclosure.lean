module

public import Frontier.VariationUpper

@[expose] public section

/-! Uniform second-order enclosure and first-order location of all supports. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

open scoped Pointwise
variable {φ : Model.X n → ℝ} {M A ρ : ℝ} {v : Model.X n}

theorem variation_frontier_collar (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hφ : Continuous φ)
    (hb : ∀ p ∈ frontier K, |φ p| ≤ M)
    (ht : 0 ≤ t) (ho : Outer (normalVariation K φ t) x v) :
    |signedSupport K x| ≤ t*M := by
  have hlo : ∀ p ∈ frontier K, -M ≤ φ p := fun p hp => (abs_le.mp (hb p hp)).1
  refine abs_le.mpr ⟨?_,?_⟩
  · by_contra! hh
    have hi : {y | signedSupport K y < -(t*M)} ⊆ normalVariation K φ t :=
      fun _ hy => signedSupport_deep_mem_variation hn hk hr hs hφ hlo ht
        (le_of_lt (show signedSupport K _ < -(t*M) from hy))
    exact (outer_on_frontier ho).2
      (interior_maximal hi (isOpen_lt (continuous_signedSupport hn hk) continuous_const) hh)
  · obtain ⟨p,hp,hd⟩ := normalVariation_approximation hn hk hr hs
      (φ := φ) (M := M) (fun p hp => (Real.norm_eq_abs _).trans_le (hb p hp)) t 0 x ho.1
    rw [normalVariation_zero hn hk] at hp
    rw [sub_zero,abs_of_nonneg ht,dist_eq_norm] at hd
    have h0 := (signedSupport_nonpos_iff hn hk).mpr hp
    have he := lipschitzWith_iff_norm_sub_le.mp (signedSupport_lipschitz hn hk) x p
    rw [NNReal.coe_one,one_mul,Real.norm_eq_abs] at he
    linarith only [h0,(abs_le.mp he).2,hd]

/-- The constants are uniform over the entire displaced set and over all
support pairs. No closure and no smoothness of the varied body are needed. -/
theorem eventually_variation_enclosure (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hφ : Continuous φ)
    (hf : ConcaveOn ℝ univ φ) :
    ∃ M : ℝ, 0 < M ∧
      (∀ p ∈ K + closedBall (0 : Model.X n) 1, ∀ x, φ x - φ p ≤ (2*M) * ‖x-p‖) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Model.body (normalVariation K φ t) ∧
        (∀ x v, Outer (normalVariation K φ t) x v → |signedSupport K x| ≤ t*M) ∧
        ∀ A : ℝ, 2*M*M ≤ A →
          {x | signedSupport K x - t * φ x ≤ -(A*t^2)} ⊆ normalVariation K φ t ∧
          normalVariation K φ t ⊆ {x | signedSupport K x - t * φ x ≤ A*t^2} := by
  obtain ⟨M,hM,hb,hl⟩ := concave_collar_bounds hk hφ hf
  refine ⟨M,hM,hl,?_⟩
  have htM : Tendsto (fun t : ℝ => t*M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const M
  filter_upwards [self_mem_nhdsWithin,htM.eventually (gt_mem_nhds hr),
    htM.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t htp hm h1
  have ht : 0 ≤ t := (show 0 < t from htp).le
  change t*M < r at hm
  change t*M < 1/2 at h1
  refine ⟨body_normalVariation hn hk hr hs hφ (fun p h => (abs_le.mp (hb p h)).1) ht hm,
    fun _ _ h => variation_frontier_collar hn hk hr hs hφ hb ht h,fun A hA => ⟨?_,?_⟩⟩
  · refine signedSupport_sublevel_subset_variation hn hk hr hs hφ hb ht hm.le
      (by positivity) (by linarith) hA ?_
    exact fun x p hp => hl p (mem_add.mpr
      ⟨p,hk.1.isClosed.frontier_subset hp,0,by simp,add_zero _⟩) x
  · exact variation_subset_sublevel hn hk hr hs hf hM hb hl ht hm.le (by linarith) hA


end Crossing.Contact
end
