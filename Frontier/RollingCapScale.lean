import Frontier.CapTransfer

/-! Extract the numerical cap constant from the existing CapGain argument.
The existential interface there remains unchanged. -/
open Set Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ}
  {v r R B C b : ℝ} {p u o : Model.X n}

/-- The explicit refinement of cap_spread_of_gain fixes the constant
before choosing the convex body. -/
theorem cap_spread_of_gain_explicit (hk : Model.body K) (hK : Model.perimeter K < ⊤)
    (hC : 0 ≤ C)
    (hinner : ∀ E ⊆ K, Convex ℝ E →
      Model.perimeter K ≤ Model.perimeter E + ENNReal.ofReal C * volume (K \ E))
    (hgain : CapTestGain K C) :
    CapSpread K (2 / Real.sqrt ((C+1)^2 * (C+1+2*(n : ℝ)))) 1 := by
  intro u e hu he hue t ht ht'
  let A := K ∩ {x | bodySupport K u - t^2 ≤ inner ℝ u x}
  let E := shortenedBody K u (t^2)
  obtain ⟨p,hp,hp',_⟩ := bodySupport_max hk u
  have ha : A.Nonempty := ⟨p,hp,by change bodySupport K u - t^2 ≤ _; rw [hp'];exact sub_le_self _ (sq_nonneg _)⟩
  have hc : IsCompact A := hk.1.inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn ha (f := fun z => inner ℝ e z) (by fun_prop)
  obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn ha (f := fun z => inner ℝ e z) (by fun_prop)
  let d := (inner ℝ e x + inner ℝ e y) / 2
  let l := (inner ℝ e x - inner ℝ e y) / 2
  have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr (hmax hy)) (by norm_num)
  have hsl : ∀ z ∈ K, bodySupport K u - t^2 ≤ inner ℝ u z → |inner ℝ e z - d| ≤ l := by
    intro z hz hz'
    have hza : z ∈ A := ⟨hz,hz'⟩
    have h₁ : inner ℝ e y ≤ inner ℝ e z := hmin hza
    have h₂ : inner ℝ e z ≤ inner ℝ e x := hmax hza
    unfold d l
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  have hs : E ⊆ K := inter_subset_left
  have hcv : Convex ℝ E := hk.2.1.inter
    (convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _)
  have hdiff : K \ E = K ∩ {x | 0 < inner ℝ u x - (bodySupport K u - t^2)} := by
    ext z
    simp only [E, shortenedBody, mem_sdiff, mem_inter_iff, mem_ofPred_eq,sub_pos]
    by_cases hz : z ∈ K <;> simp [hz]
  have hv : 0 < volume.real (K \ E) := by
    rw [hdiff]
    exact cap_volume_pos hk u (sq_pos_of_pos ht)
  have hf : volume (K \ E) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt hk.1.measure_lt_top).ne
  have hz := hgain u e hu he hue (t^2) (sq_pos_of_pos ht) (by nlinarith only [ht,ht']) d l hl hsl
  have hb := transfer_inner_compare hK hC hv hf (hinner E hs hcv) hz
  have h := halfwidth_of_loss (Nat.cast_nonneg n) hC ht ht'.le hl hb
  refine ⟨x,hx.1,y,hy.1,hx.2,hy.2,?_⟩
  rw [inner_sub_right]
  unfold l at h
  linarith only [h]

end Crossing.Contact
end
