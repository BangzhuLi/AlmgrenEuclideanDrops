module

public import Frontier.TubeLipschitz
public import Frontier.TubeCylinder

@[expose] public section

/-! The normal saturation of a surface-null set in one patch is volume-null. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r t b : ℝ}
variable {g : Model.X n → ℝ} {v a : ℝ}

theorem normalFoot_local_null (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hs : InnerSpheres K r) (hp : Outer K p u)
    {Q : Model.X n → Prop}
    (ha : ∀ᵐ x ∂(hausdorffMeasure ((n-1:ℕ):ℝ)).restrict (frontier K), Q x)
    (hb : 0 ≤ b) :
    volume {x | -(r/2) < signedSupport K x ∧ |signedSupport K x| ≤ b ∧
      normalFoot K x ∈ ball p (r/4) ∧ ¬Q (normalFoot K x)} = 0 := by
  let z := fun y => chartCoordinate hp.2.1 (y-p)
  let t := fun y => inner ℝ u (y-p)
  let X := fun y => chartSurface K p u (z y)
  let N := gradient (signedSupport K)
  let F := fun y => X y + t y • N (X y)
  let D := {y | z y ∈ ball (0 : tangentSpace u) (r/4) ∧ |t y| ≤ b ∧ ¬Q (X y)}
  have hz : volume D = 0 := by
    have h := chart_projection_ae p hp.2.1
      ((ae_restrict_iff' measurableSet_ball).mp (rolling_chart_ae hn hk hr hs hp ha))
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    intro y hy h'
    exact hy.2.2 (h' hy.1)
  have hF : volume (F '' D) = 0 := by
    exact haar_null_lipschitz_image volume ((chart_normal_lipschitz hn hk hr hs hp hb).mono
      (show D ⊆ _ from fun y hy => ⟨hy.1,hy.2.1⟩)) hz
  refine measure_mono_null ?_ hF
  rintro x ⟨hx,hb',hnear,hbad⟩
  obtain ⟨hf,he⟩ := normalFoot_collar hn hk hr hs hx
  obtain ⟨hw,hg⟩ := chartSurface_inverse hk hs hp hr hf hnear
  obtain ⟨y,hz',ht⟩ := tube_split_right p hp.2.1
    (chartCoordinate hp.2.1 (normalFoot K x-p)) (signedSupport K x)
  have hxy : X y = normalFoot K x := by unfold X z; rw [hz',hg]
  refine ⟨y,⟨by unfold z; rw [hz']; exact hw,?_,?_⟩,?_⟩
  · exact (congrArg abs ht).trans_le hb'
  · rw [hxy]; exact hbad
  · unfold F t N
    rw [hxy,ht,he,normalFoot,sub_add_cancel]

end Crossing.Contact
end
