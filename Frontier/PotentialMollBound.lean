import Frontier.PotentialMollGerm
import OAI.Analysis.BiholderTransport.Convexity.AlexandrovDerivative

/-! Local eventual equality is uniform on a neighborhood of each compact
set. A bound for the original subgradients therefore passes to the smooth
gradients with the same constant. -/
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {ψ k : Model.X n → ℝ} {S V K : Set (Model.X n)}
  {H : ℝ} {Φ : ℕ → Model.X n → ℝ} {L : ℕ → ℝ≥0} {s : ℕ → ℝ}

theorem compact_eventually_eqOn (hK : IsCompact K)
    (he : ∀ x ∈ K, ∃ W ∈ 𝓝 x, ∀ᶠ i in atTop, EqOn ψ (Φ i) W) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ᶠ i in atTop, EqOn ψ (Φ i) U := by
  let A := fun i : ℕ => {z | ∀ j, i ≤ j → ψ z = Φ j z}
  have hA : Monotone A := by
    intro i j hij z hz l hlj
    exact hz l (hij.trans hlj)
  have hs : K ⊆ ⋃ i, interior (A i) := by
    intro x hx
    obtain ⟨W,hw,h⟩ := he x hx
    obtain ⟨i,hi⟩ := eventually_atTop.1 h
    exact mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr
      (mem_of_superset hw (fun _ hz j hj => hi j hj hz))⟩
  obtain ⟨i,hi⟩ := hK.elim_directed_cover (fun i => interior (A i))
    (fun _ => isOpen_interior) hs (directed_of_isDirected_le fun _ _ hij =>
      interior_mono (hA hij))
  refine ⟨interior (A i),isOpen_interior,hi,?_⟩
  filter_upwards [eventually_ge_atTop i] with j hj
  exact fun _ hz => (interior_subset hz : _ ∈ A i) j hj

theorem potentialMoll_gradient_on_compact (hK : IsCompact K) (ho : IsOpen V) (hKV : K ⊆ V)
    (he : ∀ x ∈ K, ∃ W ∈ 𝓝 x, ∀ᶠ i in atTop, EqOn ψ (Φ i) W)
    (hb : ∀ y ∈ V, ‖gradient ψ y‖ ≤ H)
    (hl : ∀ i, LipschitzWith (L i) (Φ i)) (hc : ∀ i, ConvexOn ℝ univ (Φ i))
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hr : Tendsto s atTop (𝓝[>] 0)) :
    ∀ᶠ i in atTop, ∀ y ∈ K, ‖gradient (potentialMoll volume k (Φ i) (s i)) y‖ ≤ H := by
  obtain ⟨U,hu,hku,heq⟩ := compact_eventually_eqOn hK he
  obtain ⟨d,hd,hsub⟩ := hK.exists_cthickening_subset_open (hu.inter ho)
    (subset_inter hku hKV)
  have hr₀ : Tendsto s atTop (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
  filter_upwards [heq,hr.eventually self_mem_nhdsWithin,
    hr₀.eventually (gt_mem_nhds (half_pos hd))] with i hi hi₀ hsmall
  intro y hy
  rw [(smooth_potential_moll (hl i) (hc i) hk hs hp hm hi₀).2.2.2]
  refine moll_norm_on_half_ball hk.continuous hs hp hm hi₀
    (le_of_lt (show s i < d / 2 from hsmall)) ?_ (mem_ball_self (half_pos hd))
  intro z hz
  obtain ⟨hzu,hzv⟩ := hsub (mem_cthickening_of_dist_le _ _ _ _ hy (mem_ball.mp hz).le)
  have H₁ := gradient_germ_eq (hi.eventuallyEq_of_mem (hu.mem_nhds hzu))
  rw [← H₁.eq_of_nhds]
  exact hb z hzv

theorem potentialMoll_gradient_of_subgradient_bound (hK : IsCompact K)
    (ho : IsOpen V) (hKV : K ⊆ V) (hVS : V ⊆ S) (hψ : ConvexOn ℝ S ψ)
    (he : ∀ x ∈ K, ∃ W ∈ 𝓝 x, ∀ᶠ i in atTop, EqOn ψ (Φ i) W)
    (hH : 0 ≤ H) (hb : ∀ y ∈ V, ∀ z, IsSubgradientOn ψ S y z → ‖z‖ ≤ H)
    (hl : ∀ i, LipschitzWith (L i) (Φ i)) (hc : ∀ i, ConvexOn ℝ univ (Φ i))
    (hk : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hp : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1)
    (hr : Tendsto s atTop (𝓝[>] 0)) :
    ∀ᶠ i in atTop, ∀ y ∈ K, ‖gradient (potentialMoll volume k (Φ i) (s i)) y‖ ≤ H := by
  refine potentialMoll_gradient_on_compact hK ho hKV he ?_ hl hc hk hs hp hm hr
  intro y hy
  by_cases hd : DifferentiableAt ℝ ψ y
  · exact hb y hy _ (gradient_subgradient_on hψ (hVS hy) hd.hasFDerivAt)
  unfold gradient
  rw [fderiv_zero_of_not_differentiableAt hd,map_zero,norm_zero]
  exact hH

end Crossing.Contact
end
