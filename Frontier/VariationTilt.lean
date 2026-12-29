module

public import Frontier.SupportProbe
public import Frontier.VariationEnclosure

@[expose] public section
/-! The quadratic bound is uniform over all supports at corners as well. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

open scoped Pointwise
variable {φ : Model.X n → ℝ} {M A ρ : ℝ} {v : Model.X n}


theorem support_tilt_sq (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hu : SignedMax K x u)
    (hx : -(r/2) < signedSupport K x) (hc : |signedSupport K x| ≤ 1/2)
    (hρ : 0 < ρ) (hρr : 4*ρ ≤ r) (hρ1 : 4*ρ ≤ 1)
    (hl : ∀ p ∈ K + closedBall (0 : Model.X n) 1, ∀ y, φ y - φ p ≤ (2*M) * ‖y-p‖)
    (ht : 0 ≤ t) (hA : 0 ≤ A)
    (hlo : {z | signedSupport K z - t * φ z ≤ -(A*t^2)} ⊆ normalVariation K φ t)
    (hhi : normalVariation K φ t ⊆ {z | signedSupport K z - t * φ z ≤ A*t^2})
    (ho : Outer (normalVariation K φ t) x v) :
    ‖v-u‖^2 ≤ (16*A/ρ + 64*M^2)*t^2 := by
  by_cases hv : v = u
  · rw [hv,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  let y := x + ρ • (v-u)
  have he : -(A*t^2) < signedSupport K y - t * φ y :=
    lt_of_not_ge fun hy => support_probe_outside ho hu.1 hv hρ (hlo hy)
  have hi : signedSupport K x - t * φ x ≤ A*t^2 := hhi ho.1
  have hb : signedSupport K y ≤ signedSupport K x - ρ/4 * ‖v-u‖^2 :=
    signedSupport_probe_drop hn hk hr hs hu ho.2.1 hx hρ hρr
  have hm : y ∈ K + closedBall (0 : Model.X n) 1 :=
    support_probe_near hn hk hu.1 ho.2.1 hc hρ hρ1
  have hd : ‖x-y‖ = ρ * ‖v-u‖ := by
    unfold y
    rw [norm_sub_rev,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
  have hp := hl y hm x
  rw [hd] at hp
  apply le_of_mul_le_mul_left _ hρ
  have hρ' : ρ * (16*A/ρ + 64*M^2)*t^2 = (16*A + ρ*64*M^2)*t^2 := by
    field_simp
  rw [← mul_assoc,hρ']
  linarith only [he,hi,hb,mul_le_mul_of_nonneg_left hp ht,
    mul_nonneg hρ.le (sq_nonneg (‖v-u‖ - 8*M*t))]

/-- A single constant for every support pair at every small positive time.
The comparison normal is evaluated on the old signed-distance collar. -/
theorem eventually_variation_tilt (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hφ : Continuous φ)
    (hf : ConcaveOn ℝ univ φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Model.body (normalVariation K φ t) ∧
      ∀ x v, Outer (normalVariation K φ t) x v →
        |signedSupport K x| ≤ C*t ∧ -(r/2) < signedSupport K x ∧
        ‖gradient (signedSupport K) x‖ = 1 ∧
        ‖v - gradient (signedSupport K) x‖ ≤ C*t := by
  obtain ⟨M,hM,hl,he⟩ := eventually_variation_enclosure hn hk hr hs hφ hf
  let ρ := min r 1 / 4
  let A := 2*M*M
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  let D := 16*A/ρ + 64*M^2
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨max M (Real.sqrt D),hM.trans_le (le_max_left _ _),?_⟩
  have htM : Tendsto (fun t : ℝ => t*M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const M
  filter_upwards [he,self_mem_nhdsWithin,htM.eventually (gt_mem_nhds (half_pos hr)),
    htM.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t htp hpos htr h1
  have ht : 0 ≤ t := (show 0 < t from hpos).le
  change t*M < r/2 at htr
  change t*M < 1/2 at h1
  refine ⟨htp.1,fun x v ho => ?_⟩
  have hc := htp.2.1 x v ho
  have hx : -(r/2) < signedSupport K x := by linarith only [(abs_le.mp hc).1,htr]
  have hu := (signed_collar hn hk hr hs).2.1 x hx
  obtain ⟨hlo,hhi⟩ := htp.2.2 A le_rfl
  have hb := support_tilt_sq hn hk hr hs hu hx (hc.trans h1.le) hρ
    (by unfold ρ; linarith only [min_le_left r (1:ℝ)])
    (by unfold ρ; linarith only [min_le_right r (1:ℝ)]) hl ht hA hlo hhi ho
  refine ⟨hc.trans ?_,hx,hu.1,?_⟩
  · rw [mul_comm t]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) ht
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right M (Real.sqrt D)) ht)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hD]
    exact hb


end Crossing.Contact
end
