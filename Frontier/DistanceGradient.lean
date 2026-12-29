module

public import Frontier.SignedCollar
public import Frontier.SupportGradient

@[expose] public section

/-! The support formula realizes the signed distance, and its gradient
on a collar realizes every maximizing direction. -/
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p q u x y : Model.X n} {r t : ℝ}

theorem signedSupport_abs (hn : 1 ≤ n) (hk : Model.body K) (x : Model.X n) :
    |signedSupport K x| = infDist x (frontier K) := by
  obtain ⟨u,hu⟩ := signedSupport_max hn hk x
  have hp := outer_on_frontier (signedMax_outer hk hu)
  apply le_antisymm
  · by_contra! hl
    obtain ⟨y,hy,hd⟩ := (infDist_lt_iff (x := x) (s := frontier K) ⟨_,hp⟩).mp hl
    have h := (signedSupport_lipschitz hn hk).dist_le_mul x y
    rw [signedSupport_frontier hn hk hy,dist_zero_right,Real.norm_eq_abs,
      NNReal.coe_one,one_mul] at h
    exact hd.not_ge h
  · refine (infDist_le_dist_of_mem hp).trans ?_
    rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,hu.1,mul_one]

theorem signed_collar (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r) (h : InnerSpheres K r) :
    let d := signedSupport K
    let U := {x | -(r/2) < d x}
    ContDiffOn ℝ 1 d U ∧
    (∀ x ∈ U, SignedMax K x (gradient d x)) ∧
    (∀ x ∈ U, ∀ y ∈ U, ‖gradient d x - gradient d y‖ ≤ (2/r)*‖x-y‖) := by
  let U := {x | -(r/2) < signedSupport K x}
  have ho : IsOpen U := isOpen_lt continuous_const (continuous_signedSupport hn hk)
  choose V hV using signedSupport_max hn hk
  have hl (x) (hx : x ∈ U) (y) (hy : y ∈ U) : ‖V x - V y‖ ≤ (2/r)*‖x-y‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith only [signedMax_lipschitz hk hr h (hV x) (hV y) hx hy]
  obtain ⟨hg,hc,_⟩ := smooth_of_lipschitz_support ho (by positivity : 0 ≤ 2/r)
    (fun x _ y _ => signedSupport_lower hk (hV x) y) hl
  refine ⟨hc,?_,?_⟩
  · intro x hx
    rw [(hg x hx).gradient]
    exact hV x
  · intro x hx y hy
    rw [(hg x hx).gradient,(hg y hy).gradient]
    exact hl x hx y hy

theorem signedMax_gradient (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (h : InnerSpheres K r) (hx : -(r/2) < signedSupport K x) (hu : SignedMax K x u) :
    gradient (signedSupport K) x = u := by
  have hel := signedMax_lipschitz hk hr h ((signed_collar hn hk hr h).2.1 x hx) hu hx hx
  rw [sub_self,norm_zero] at hel
  by_contra he
  exact (mul_pos (half_pos hr) (norm_sub_pos_iff.mpr he)).not_ge hel

theorem signedSupport_gradient_outer (hn : 1 ≤ n) (hk : Model.body K) (hr : 0 < r)
    (h : InnerSpheres K r) (hp : Outer K p u) :
    gradient (signedSupport K) p = u := by
  have hz := signedSupport_frontier hn hk (outer_on_frontier hp)
  apply signedMax_gradient hn hk hr h (by rw [hz]; linarith)
  exact ⟨hp.2.1,by rw [hz,bodySupport_outer hk hp,sub_self]⟩

end Crossing.Contact
end
