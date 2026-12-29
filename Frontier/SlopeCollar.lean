module

public import Frontier.SlopeHausdorff
public import Frontier.LevelDomain

@[expose] public section

/-! Quantitative link to the two-sided signed-support collars in the
defect sequences. It does not require a curvature lower bound. -/
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian
variable {n : ℕ} {K A : Set (Model.X n)} {p : Model.X n} {r D t : ℝ}
  {S : ℕ → Set (Model.X n)} {η δ : ℕ → ℝ}
  {u : ℕ → Model.X n → Model.X n} {g : Model.X n → ℝ} {v : ℝ}

/-- A signed inner margin and a bound for the largest distance to its
center give a linear Hausdorff estimate for any intervening set. -/
theorem signed_collar_hausdorff_le (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hp : signedSupport K p ≤ -r)
    (hD : ∀ x ∈ K, ‖x-p‖ ≤ D) (ht : t ∈ Icc (0:ℝ) r)
    (hlo : {z | signedSupport K z ≤ -t} ⊆ A)
    (hhi : A ⊆ {z | signedSupport K z ≤ t}) :
    hausdorffDist A K ≤ max 1 (D/r) * t := by
  have h1 : t ≤ max 1 (D/r) * t := le_mul_of_one_le_left ht.1 (le_max_left _ _)
  refine hausdorffDist_le_of_mem_dist (ht.1.trans h1) ?_ ?_
  · intro x hx
    by_cases hxK : x ∈ K
    · exact ⟨x,hxK,(dist_self x).trans_le (ht.1.trans h1)⟩
    obtain ⟨w,hw⟩ := signedSupport_max hn hk x
    have hx' : 0 < signedSupport K x :=
      lt_of_not_ge (mt (signedSupport_nonpos_iff hn hk).mp hxK)
    refine ⟨_,(signedMax_outer hk hw).1,?_⟩
    rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg hx'.le,hw.1,mul_one]
    exact (show signedSupport K x ≤ t from hhi hx).trans h1
  intro x hx
  let a := t/r
  have ha0 : 0 ≤ a := div_nonneg ht.1 hr.le
  have ha1 : a ≤ 1 := (div_le_one hr).mpr ht.2
  have hmul : a*r = t := div_mul_cancel₀ _ hr.ne'
  let y := (1-a) • x + a • p
  have hy : y ∈ A := by
    apply hlo
    change signedSupport K y ≤ -t
    refine ((signedSupport_convex hn hk).2 (mem_univ x) (mem_univ p)
      (sub_nonneg.mpr ha1) ha0 (by ring)).trans ?_
    simp only [smul_eq_mul]
    linarith only [hmul,mul_le_mul_of_nonneg_left hp ha0,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1)
        ((signedSupport_nonpos_iff hn hk).mpr hx)]
  refine ⟨y,hy,?_⟩
  have hid : x-y = a • (x-p) := by
    unfold y
    rw [smul_sub,sub_smul,one_smul]
    abel
  rw [dist_eq_norm,hid,norm_smul,Real.norm_of_nonneg ha0]
  calc
    _ ≤ a * D := mul_le_mul_of_nonneg_left (hD x hx) ha0
    _ = (D/r) * t := by unfold a; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ht.1

/-- Shrinking signed collars imply Hausdorff convergence. -/
theorem hausdorff_of_signed_collars (hn : 1 ≤ n) (hk : Model.body K)
    (hη : Tendsto η atTop (𝓝 0)) (hpos : ∀ j, 0 ≤ η j)
    (hlo : ∀ j, {z | signedSupport K z ≤ -η j} ⊆ S j)
    (hhi : ∀ j, S j ⊆ {z | signedSupport K z ≤ η j}) :
    Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0) := by
  obtain ⟨p,r,hr,hb⟩ := signed_inner_ball hn hk
  have hp : signedSupport K p ≤ -r := hb (mem_closedBall_self hr.le)
  obtain ⟨D,hD⟩ := hk.1.exists_bound_of_continuousOn
    (show Continuous (fun x : Model.X n => x-p) from continuous_id.sub continuous_const).continuousOn
  have ht := hη.const_mul (max 1 (D/r))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => hausdorffDist_nonneg) ?_
  filter_upwards [hη.eventually (gt_mem_nhds hr)] with j hj
  exact signed_collar_hausdorff_le hn hk hr hp hD ⟨hpos j,hj.le⟩ (hlo j) (hhi j)

/-- The collar hypotheses and supporting fields in the obstruction
sequence already yield a locally uniformly convergent subsequence. -/
theorem convex_min_collar_slope_subsequence (hn : 1 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hm : Model.convexMin g v K)
    (hs : ∀ j, Model.body (S j)) (hη : Tendsto η atTop (𝓝 0)) (hpos : ∀ j, 0 ≤ η j)
    (hlo : ∀ j, {z | signedSupport K z ≤ -η j} ⊆ S j)
    (hhi : ∀ j, S j ⊆ {z | signedSupport K z ≤ η j})
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hδ : ∀ j, δ j ∈ Icc (0:ℝ) 1) :
    ∃ (φ : ℕ → ℕ) (p : Model.X n → Model.X n), StrictMono φ ∧
      ContinuousOn p (interior K) ∧
      TendstoLocallyUniformlyOn (fun j => slope (envelope (S (φ j))) (u (φ j)) (δ (φ j)))
        p atTop (interior K) :=
  convex_min_slope_subsequence hn hv hg hm hs
    (hausdorff_of_signed_collars hn hm.1 hη hpos hlo hhi) hu hδ

end Crossing.Contact
end