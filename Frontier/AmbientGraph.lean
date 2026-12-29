module

public import Frontier.TangentGraphEuler
public import Frontier.NormalTrace

@[expose] public section

/-! Ambient defining functions recovered from the actual tangent-height chart.
The chart is extended in the normal direction with slope one. -/
open Set Filter Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {n : ℕ} {K : Set (Model.X n)} {p u x : Model.X n} {r : ℝ}

def ambientGraphLevel (K : Set (Model.X n)) (p : Model.X n) (hu : ‖u‖ = 1)
    (x : Model.X n) : ℝ :=
  inner ℝ u (x-p) + tangentHeight K p u (chartCoordinate hu (x-p))

theorem chartCoordinate_mem (hu : ‖u‖ = 1) (hx : x ∈ ball p (r/4)) :
    chartCoordinate hu (x-p) ∈ ball 0 (r/4) := by
  rw [mem_ball,dist_eq_norm] at hx
  rw [mem_ball,dist_zero_right]
  have h : ‖chartCoordinate hu (x-p)‖^2 ≤ ‖x-p‖^2 := P_contract_sq hu _
  exact (le_of_sq_le_sq h (norm_nonneg _)).trans_lt hx

theorem ambientGraphLevel_region (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) (hx : x ∈ ball p (r/4)) :
    x ∈ K ↔ ambientGraphLevel K p hp.2.1 x ≤ 0 := by
  let z := chartCoordinate hp.2.1 (x-p)
  let t := inner ℝ u (x-p)
  have ht : |t| ≤ ‖x-p‖ := by
    simpa only [hp.2.1,one_mul] using abs_real_inner_le_norm u (x-p)
  have hz := chartCoordinate_mem hp.2.1 hx
  rw [mem_ball,dist_zero_right] at hz
  rw [mem_ball,dist_eq_norm] at hx
  have he : p + (z : Model.X n) + t • u = x := by
    change p + (x-p - t • u) + t • u = x
    abel
  have h := (((rolling_chart hk hs hp hr).2.2.2.2.2.2
    (z : Model.X n) z.2 hz).2 t (ht.trans_lt hx)).1
  rw [he] at h
  rw [h]
  change t ≤ -fibreLevel K u (p + (z : Model.X n)) ↔
    t + fibreLevel K u (p + (z : Model.X n)) ≤ 0
  constructor <;> intro h' <;> linarith only [h']

theorem ambientGraphLevel_regular (hu : ‖u‖ = 1) {k : ℕ∞ω}
    (hc : ContDiffOn ℝ k (tangentHeight K p u) (ball 0 (r/4))) :
    ContDiffOn ℝ k (ambientGraphLevel K p hu) (ball p (r/4)) := by
  have hpr : ContDiff ℝ k (fun y => chartCoordinate hu (y-p)) :=
    (chartCoordinate hu).contDiff.comp (contDiff_id.sub contDiff_const)
  have hn : ContDiff ℝ k (fun y => inner ℝ u (y-p)) :=
    (innerSL ℝ u).contDiff.comp (contDiff_id.sub contDiff_const)
  exact hn.contDiffOn.add (hc.comp hpr.contDiffOn (fun _ hy => chartCoordinate_mem hu hy))

theorem ambientGraphLevel_gradient (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) (hx : x ∈ ball p (r/4)) :
    gradient (ambientGraphLevel K p hp.2.1) x =
      u + ((gradient (tangentHeight K p u) (chartCoordinate hp.2.1 (x-p)) : tangentSpace u) : Model.X n) := by
  let B := chartCoordinate hp.2.1
  let U := tangentHeight K p u
  let z := B (x-p)
  have hd : DifferentiableAt ℝ U z :=
    (tangentHeight_hasGradient hk hr hs hp (chartCoordinate_mem hp.2.1 hx)).hasFDerivAt.differentiableAt
  have hB : HasFDerivAt (fun y => B (y-p)) B x := by
    simp only [map_sub]
    exact B.hasFDerivAt.sub_const _
  have hn : HasFDerivAt (fun y => inner ℝ u (y-p)) (innerSL ℝ u) x := by
    simp only [inner_sub_right]
    exact (innerSL ℝ u).hasFDerivAt.sub_const _
  have he := hn.add (hd.hasFDerivAt.comp x hB)
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hform : InnerProductSpace.toDual ℝ (Model.X n) (u + ((gradient U z : tangentSpace u) : Model.X n)) =
      innerSL ℝ u + (fderiv ℝ U z).comp B := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply,inner_add_left,_root_.add_apply,
      ContinuousLinearMap.comp_apply,hd.hasGradientAt.fderiv_apply,Submodule.coe_inner]
    change inner ℝ u w + inner ℝ ((gradient U z : tangentSpace u) : Model.X n) w =
      inner ℝ u w + inner ℝ ((gradient U z : tangentSpace u) : Model.X n) (P u w)
    have ho : inner ℝ ((gradient U z : tangentSpace u) : Model.X n) u = 0 :=
      (real_inner_comm _ _).trans (gradient U z).2
    rw [P_apply,inner_sub_right,real_inner_smul_right,ho,mul_zero,sub_zero]
  change HasFDerivAt _ ((InnerProductSpace.toDual ℝ (Model.X n)) (u + ((gradient U z : tangentSpace u) : Model.X n))) x
  rw [hform]
  exact he

theorem ambientGraphLevel_nonzero (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) (hx : x ∈ ball p (r/4)) :
    gradient (ambientGraphLevel K p hp.2.1) x ≠ 0 := by
  let q := gradient (tangentHeight K p u) (chartCoordinate hp.2.1 (x-p))
  have h : inner ℝ u (q : Model.X n) = 0 := q.2
  intro hz
  have hzero := congrArg (inner ℝ u) hz
  rw [ambientGraphLevel_gradient hk hr hs hp hx,inner_add_right,real_inner_self_eq_norm_sq,
    h,inner_zero_right,add_zero,hp.2.1,one_pow] at hzero
  exact one_ne_zero hzero

theorem ambientGraphLevel_center (hk : Model.body K) (hr : 0 < r)
    (hs : InnerSpheres K r) (hp : Outer K p u) :
    ambientGraphLevel K p hp.2.1 p = 0 ∧
    gradient (ambientGraphLevel K p hp.2.1) p = u := by
  obtain ⟨_,_,h0,hg,_⟩ := tangentHeight_regular hk hr hs hp
  rw [ambientGraphLevel_gradient hk hr hs hp (mem_ball_self (by positivity : 0 < r/4))]
  simp [ambientGraphLevel,h0,hg]

end Crossing.Contact
end
