module

public import Frontier.AlignedMonotone

@[expose] public section

/-! The two separation tests for the normalized comparison. Strict
monotonicity suffices in the forward direction. The inverse direction
needs only continuity, even to force uniform convergence of all values. -/
open Set Filter Metric
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {U : Set (Model.X n)} {p : Model.X n → Model.X n}
  {P : ℕ → Model.X n → Model.X n}

/-- Local uniform convergence is stable along moving core points and a
cofinal sequence of indices. -/
theorem core_slope_tendsto (hu : IsOpen U) (hp : ContinuousOn p U)
    (hP : TendstoLocallyUniformlyOn P p atTop U)
    {k : ℕ → ℕ} {z : ℕ → Model.X n} {x : Model.X n} (hx : x ∈ U)
    (hk : Tendsto k atTop atTop) (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun j => P (k j) (z j)) atTop (𝓝 (p x)) := by
  have ht : TendstoLocallyUniformlyOn (fun j => P (k j)) p atTop U := by
    intro V hV y hy
    obtain ⟨W,hW,hW'⟩ := hP V hV y hy
    exact ⟨W,hW,hk.eventually hW'⟩
  exact ht.tendsto_comp (hp x hx) hx
    (tendsto_nhdsWithin_iff.mpr ⟨hz,hz.eventually (hu.mem_nhds hx)⟩)

private theorem ray_core {x : Model.X n} (d : Model.X n) :
    Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [zero_smul,add_zero] using
    (ht.smul (tendsto_const_nhds (x := d))).const_add x

theorem forward_ray_comparison (hu : IsOpen U)
    (hm : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 0 < ⟪p x - p y, x-y⟫)
    (a : Model.X n) (x : Model.X n) (hx : x ∈ U)
    (d : Model.X n) (hd : ‖d‖ = 1) (b : ℝ) (hb : 0 ≤ b) :
    ∃ w ∈ U, ⟪p x - p w, d + b • (x+a - (w+a))⟫ < 0 := by
  have hpos : 0 < b+1 := by positivity
  obtain ⟨t,hw,ht,ht'⟩ := (((ray_core d).eventually (hu.mem_nhds hx)).and
    (Ioo_mem_nhdsGT (inv_pos.mpr hpos))).exists
  let w := x + t • d
  have hwt : x-w = -(t • d) := by unfold w; abel
  have hne : x ≠ w := by
    intro he
    have hh := congrArg norm hwt
    rw [sub_eq_zero.mpr he,norm_zero,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_pos ht,hd,mul_one] at hh
    exact ht.ne hh
  have hh := hm x hx w hw hne
  rw [hwt,inner_neg_right,real_inner_smul_right] at hh
  have hinner : ⟪p x - p w,d⟫ < 0 := by
    by_contra! hbad
    linarith only [hh,mul_nonneg ht.le hbad]
  have hbt : 0 < 1-b*t := by
    rw [← one_div,lt_div_iff₀ hpos] at ht'
    nlinarith
  refine ⟨w,hw,?_⟩
  rw [add_sub_add_right_eq_sub,hwt,inner_add_right,real_inner_smul_right,
    inner_neg_right,real_inner_smul_right]
  linarith only [mul_neg_of_pos_of_neg hbt hinner]

theorem inverse_ray_comparison (hu : IsOpen U) (hp : ContinuousOn p U)
    (a : Model.X n) (x : Model.X n) (hx : x ∈ U)
    (d : Model.X n) (hd : ‖d‖ = 1) (b : ℝ) :
    ∃ w ∈ U, ⟪x+a - (w+a), d + b • (p x - p w)⟫ < 0 := by
  have hpath := ray_core (x := x) d
  have hmem := hpath.eventually (hu.mem_nhds hx)
  have ht := (hp x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hpath,hmem⟩)
  have hi := (tendsto_const_nhds (x := d)).inner (𝕜 := ℝ)
    (((ht.const_sub (p x)).const_smul b).const_add d)
  rw [sub_self,smul_zero,add_zero,real_inner_self_eq_norm_sq,hd,one_pow] at hi
  have hpos' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hw,ht',hpos⟩ := (hmem.and
    (hpos'.and (hi.eventually (lt_mem_nhds zero_lt_one)))).exists
  refine ⟨x + t • d,hw,?_⟩
  rw [add_sub_add_right_eq_sub,show x - (x+t • d) = -(t • d) by abel,
    inner_neg_left,real_inner_smul_left]
  exact neg_neg_of_pos (mul_pos ht' hpos)

end Crossing.Contact
end
