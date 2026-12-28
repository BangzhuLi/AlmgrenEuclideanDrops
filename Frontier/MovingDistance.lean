import Frontier.AlignmentWeight
import Frontier.MovingHeight
import Frontier.OuterTransfer
import Frontier.SlopeCollar

/-! Paper I, Corollary 11.3. Uniform convergence of the translated
truncated boundary distance. The Hausdorff distance is that of the
closed bodies. No convergence of their normals is needed. -/
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)}

theorem signedSupport_hausdorff_one (hn : 1 ≤ n) (hk : Model.body K)
    (hs : Model.body S) (z : Model.X n) :
    signedSupport K z ≤ signedSupport S z + hausdorffDist S K := by
  refine signedSupport_of_outer_inclusion hn hk hs ?_ z
  intro x hx
  obtain ⟨y,hy,hd⟩ := body_hausdorff_near hk hs hx
  have h := (signedSupport_lipschitz hn hk).norm_sub_le x y
  rw [Real.norm_eq_abs,NNReal.coe_one,one_mul] at h
  change signedSupport K x ≤ hausdorffDist S K
  linarith only [(abs_le.mp h).2,hd,(signedSupport_nonpos_iff hn hk).mpr hy]

theorem signedSupport_moving_le (hn : 1 ≤ n) (hk : Model.body K)
    (hs : Model.body S) (x y : Model.X n) :
    dist (signedSupport S x) (signedSupport K y) ≤ hausdorffDist S K + dist x y := by
  refine (dist_triangle _ (signedSupport K x) _).trans (add_le_add ?_ ?_)
  · have h := signedSupport_hausdorff_one hn hs hk x
    rw [hausdorffDist_comm] at h
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [h,signedSupport_hausdorff_one hn hk hs x]
  · simpa only [NNReal.coe_one,one_mul] using (signedSupport_lipschitz hn hk).dist_le_mul x y

theorem truncated_frontier_moving_le (hn : 1 ≤ n) (hk : Model.body K)
    (hs : Model.body S) (x y : Model.X n) :
    dist (min 1 (infDist x (frontier S))) (min 1 (infDist y (frontier K))) ≤
      hausdorffDist S K + dist x y := by
  have h := signedSupport_moving_le hn hk hs x y
  rw [Real.dist_eq] at h
  rw [← signedSupport_abs hn hs,← signedSupport_abs hn hk,Real.dist_eq,abs_le]
  have hmin {a b d : ℝ} (hh : |a-b| ≤ d) : min 1 |a| ≤ min 1 |b| + d := by
    rw [← min_add_add_right]
    exact min_le_min (le_add_of_nonneg_right ((abs_nonneg _).trans hh))
      (by linarith only [(abs_sub_abs_le_abs_sub a b).trans hh])
  have h₁ := hmin h
  rw [abs_sub_comm] at h
  have h₂ := hmin h
  constructor <;> linarith only [h₁,h₂]

namespace Alignment

theorem weight_moving_le (hn : 1 ≤ n) (hk : Model.body K)
    (hs : Model.body S) (y t v : Model.X n) :
    dist (weight S t y) (weight K v y) ≤ hausdorffDist S K + dist t v := by
  have h := truncated_frontier_moving_le hn hk hs (y-t) (y-v)
  rw [← signedSupport_abs hn hs,← signedSupport_abs hn hk,
    dist_eq_norm (y-t) (y-v), sub_sub_sub_cancel_left, norm_sub_rev v t, ← dist_eq_norm] at h
  exact h

theorem weight_moving_uniform {ι : Type*} {l : Filter ι}
    {S : ι → Set (Model.X n)} {u : ι → Model.X n} {t : Model.X n}
    (hn : 1 ≤ n) (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hH : Tendsto (fun j => hausdorffDist (S j) K) l (𝓝 0))
    (hu : Tendsto u l (𝓝 t)) :
    TendstoUniformly (fun j => weight (S j) (u j)) (weight K t) l := by
  have hd : Tendsto (fun j => dist (u j) t) l (𝓝 0) := by
    simpa only [dist_self] using hu.dist (tendsto_const_nhds (x := t))
  have h := hH.add hd
  rw [zero_add] at h
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with j hj y
  rw [dist_comm]
  exact (weight_moving_le hn hk (hs j) y (u j) t).trans_lt hj

theorem weight_moving_uniform_of_collars
    {S : ℕ → Set (Model.X n)} {u : ℕ → Model.X n} {t : Model.X n} {η : ℕ → ℝ}
    (hn : 1 ≤ n) (hk : Model.body K) (hs : ∀ j, Model.body (S j))
    (hη : Tendsto η atTop (𝓝 0)) (hp : ∀ j, 0 ≤ η j)
    (hlo : ∀ j, {z | signedSupport K z ≤ -η j} ⊆ S j)
    (hhi : ∀ j, S j ⊆ {z | signedSupport K z ≤ η j})
    (hu : Tendsto u atTop (𝓝 t)) :
    TendstoUniformly (fun j => weight (S j) (u j)) (weight K t) atTop :=
  weight_moving_uniform hn hk hs (hausdorff_of_signed_collars hn hk hη hp hlo hhi) hu

end Alignment
end Crossing.Contact
end
