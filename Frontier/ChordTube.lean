module

public import Frontier.ChordIntegral

@[expose] public section

/-! Uniform chord separation for a smooth sublevel of the actual
tilted mollification. It suffices to control the limiting body. -/
open Set Filter Metric MeasureTheory LiMath.Analysis
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {x y z p u v : Model.X n}
  {g k φ H : Model.X n → ℝ} {r R c b a s h t M ε : ℝ}


def tubeChordConstant (c r M : ℝ) :=
  min (chordTangentConstant c r M / 2) (1/(16*(M+1)))

theorem tubeChordConstant_pos (hc : 0 < c) (hr : 0 < r) (hM : 0 ≤ M) :
    0 < tubeChordConstant c r M := by
  unfold tubeChordConstant chordTangentConstant
  positivity

theorem chord_transfer_tangent (h : ‖u-v‖ ≤ 1/4)
    (hv : |inner ℝ v x| ≤ ‖x‖/4) : |inner ℝ u x| ≤ ‖x‖/2 := by
  have ht := (abs_real_inner_le_norm (u-v) x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [inner_sub_left] at ht
  rw [abs_le] at ht hv ⊢
  constructor <;> linarith only [ht.1,ht.2,hv.1,hv.2]

theorem chord_level_outer (hk : Model.body S) (hs : S = {y | φ y ≤ t})
    (hf : ContDiff ℝ ∞ φ) (ho : Outer S x u) (hne : gradient φ x ≠ 0) :
    φ x = t ∧ gradient φ x = ‖gradient φ x‖ • u := by
  let f := fun y => φ y - t
  have hd : ContDiff ℝ ∞ f := hf.sub contDiff_const
  have hh : gradient f x = gradient φ x := by
    exact congrArg (InnerProductSpace.toDual ℝ (Model.X n)).symm
      (((hf.differentiable (by norm_num)) x).hasFDerivAt.sub_const t).fderiv
  have hsub : ∀ y, y ∈ S ↔ f y ≤ 0 := by
    intro y
    rw [hs,mem_ofPred_eq]
    exact sub_nonpos.symm
  have hn : gradient f x ≠ 0 := by rw [hh]; exact hne
  have hz := (level_iff_frontier hk.1.isClosed hd.continuous.continuousAt hn
    (Eventually.of_forall hsub)).mpr (outer_on_frontier ho)
  have hu := level_outer_unique ho (hd.contDiffAt.of_le (by norm_num)) hz hn
    (Eventually.of_forall hsub)
  change φ x - t = 0 at hz
  refine ⟨sub_eq_zero.mp hz,?_⟩
  rw [← hu,Model.normal,hh,smul_inv_smul₀ (norm_ne_zero_iff.mpr hne)]

theorem tubeLevel_normal_bound (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hp : ContDiff ℝ ∞ k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h)
    (hx : -(r/2) < signedSupport K x - h) (hxM : ‖x‖ ≤ M)
    (hsmall : (4/r+M)*h ≤ 1/4) :
    ‖gradient (tubeLevel K k h) x‖ ≤ 2 := by
  obtain ⟨z,hz⟩ : ∃ z, k z ≠ 0 := by
    by_contra! he
    simp [he] at hm
  have hu := tubeLevel_sample_close hn hk hr hroll hp hs hpos hm hh hx hxM hsmall hz
  have hv := ((signed_collar hn hk hr hroll).2.1 _
    ((signed_moll_collar hn hk hs hh hx).self_of_nhds z hz)).1
  rw [norm_sub_rev] at hu
  linarith only [hu,hv,norm_le_norm_sub_add (gradient (tubeLevel K k h) x)
    (gradient (signedSupport K) (x-h • z))]

end Crossing.Contact
end
