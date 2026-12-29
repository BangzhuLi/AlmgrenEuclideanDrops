module

public import Frontier.LayerGain
public import Frontier.CapGain
public import Frontier.CapTest
public import Frontier.CapBlending

@[expose] public section
open Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {C : ℝ}

theorem continuous_test_div {Z : Model.X n → Model.X n} (ht : Model.test Z univ) :
    Continuous (Model.divField Z) := by
  let T : (Model.X n →L[ℝ] Model.X n) → ℝ := fun D =>
    ∑ i : Fin n, (D (EuclideanSpace.single i 1)) i
  have hT : Continuous T := continuous_finsetSum _ fun i _ =>
    (EuclideanSpace.proj i).continuous.comp
      (continuous_id.clm_apply (continuous_const (y := EuclideanSpace.single i (1 : ℝ))))
  exact hT.comp (ht.1.continuous_fderiv one_ne_zero)

private theorem gain_scalar {N t D M α S Q : ℝ}
    (hN : 1 ≤ N) (ht : 0 < t) (hD : 1 ≤ D) (hM : 0 ≤ M) (hα : 1 ≤ α)
    (hS : S ≤ N * (t / (4*N*(M+α))) / t * Q) :
    Q * (α/D - 1/4 - 2*N/t*(1-1/D)) ≤
    α/D * Q - (M + α + 2 / (t / (4*N*(M+α))) * (1-D⁻¹)) * S := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have ha : 0 < α := zero_lt_one.trans_le hα
  have hd : 0 ≤ 1-D⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hD)
  have hD' := zero_lt_one.trans_le hD
  have hx := mul_le_mul_of_nonneg_left hS
    (by positivity : 0 ≤ M + α + 2 / (t / (4*N*(M+α))) * (1-D⁻¹))
  refine le_trans (le_of_eq ?_) (sub_le_sub_left hx (α/D*Q))
  have hm : 0 < M + α := by positivity
  field_simp
  ring

/-- A cap field improves every test after a transition of variable
thickness. The final gain is uniform in the test. -/
theorem cap_test_gain (hn : 1 ≤ n) (hk : Model.body K) (hC : 0 ≤ C) :
    CapTestGain K C := by
  intro u e hu he hue t ht ht' d l hl hsl α B D L Y hY
  have hα : 1 ≤ α := by unfold α; linarith only [hC]
  have ha := zero_lt_one.trans_le hα
  have hB : 0 < B := by unfold B; positivity
  have hd : 0 < t/(4*B) := by positivity
  have hD : 1 ≤ D := by
    unfold D
    linarith only [hd,mul_nonneg (sq_nonneg α) (sq_nonneg l)]
  have hstrict : 1 + α^2*l^2 < D^2 := by
    unfold D
    nlinarith only [hd,sq_nonneg (α^2*l^2/2+t/(4*B))]
  let b := bodySupport K u - t
  let A := K ∩ {x | b ≤ inner ℝ u x}
  have hA : IsCompact A := hk.1.inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨Z,hZ,hZ'⟩ := exists_cap_test hA hu he hue
    (fun x hx => hsl x hx.1 hx.2) (zero_lt_one.trans_le hD) hstrict
  obtain ⟨m,hm⟩ := hk.1.exists_bound_of_continuousOn (continuous_test_div hY).continuousOn
  let M := max m 0
  have hM : 0 ≤ M := le_max_right _ _
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := zero_lt_one.trans_le hN
  let δ := t / (4*(n:ℝ)*(M+α))
  have hδ : 0 < δ := by unfold δ; positivity
  have hsδ : δ < t := by
    apply (div_lt_iff₀ (by positivity : 0 < 4*(n:ℝ)*(M+α))).mpr
    have h : 1 ≤ (n:ℝ) * (M+α) := one_le_mul_of_one_le_of_one_le hN
      (by linarith only [hM,hα])
    nlinarith only [ht,mul_le_mul_of_nonneg_left h ht.le]
  obtain ⟨W,hW,hWe,hWo,hWs⟩ := exists_capBlend_estimate hY hZ hu b hδ hD ha.le hM
  refine ⟨W,hW,?_⟩
  let E := shortenedBody K u t
  let Q := K ∩ {x | 0 < inner ℝ u x - b}
  let S := K ∩ {x | 0 < inner ℝ u x - b ∧ inner ℝ u x - b < δ}
  have hQ : MeasurableSet Q := hk.1.measurableSet.inter
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hS : MeasurableSet S := by
    refine hk.1.measurableSet.inter ?_
    change MeasurableSet ({x | 0 < inner ℝ u x - b} ∩ {x | inner ℝ u x - b < δ})
    exact ((isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)).measurableSet
  have hE : MeasurableSet E := hk.1.measurableSet.inter
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hq : K \ E = Q := by
    ext x
    simp only [E,shortenedBody,Q,b,mem_sdiff,mem_inter_iff,mem_ofPred_eq,sub_pos]
    by_cases hx : x ∈ K <;> simp [hx]
  have huq : E ∪ Q = K := by
    rw [← hq]
    have hsub : E ⊆ K := inter_subset_left
    ext x
    by_cases hx : x ∈ E
    · simp [hx,hsub hx]
    · simp [hx]
  have hdis : Disjoint E Q := by rw [← hq]; exact disjoint_sdiff_right
  have hsub : S ⊆ Q := fun _ hx => ⟨hx.1,hx.2.1⟩
  have heq (x) (hx : x ∈ E) : Model.divField W x = Model.divField Y x :=
    hWe x (sub_nonpos.mpr hx.2)
  have hz (x) (hx : x ∈ Q) := hZ' x ⟨hx.1,(sub_pos.mp (show 0 < inner ℝ u x - b from hx.2)).le⟩
  have hlow (x) (hx : x ∈ S) :
      α / D - (M + α + 2 / δ * (1-D⁻¹)) ≤ Model.divField W x := by
    obtain ⟨h₁,h₂⟩ := hz x (hsub hx)
    rw [one_div] at h₁
    exact hWs x (abs_le.mp (show |Model.divField Y x| ≤ M from
      (hm x hx.1).trans (le_max_left _ _))).1 h₂ h₁
  have hout (x) (hx : x ∈ Q) (hs : x ∉ S) : α / D ≤ Model.divField W x := by
    have he' : δ ≤ inner ℝ u x - b := le_of_not_gt fun h => hs ⟨hx.1,hx.2,h⟩
    exact ((hWo x he').trans (hz x hx).2).ge
  have hi := gain_of_layer hk.1 huq hdis hE hQ hS hsub (continuous_test_div hW) heq hlow hout
  change (∫ x in E, Model.divField Y x) + volume.real (K \ E) * L ≤ _
  rw [hq]
  exact le_trans (add_le_add le_rfl
    (gain_scalar hN ht hD hM hα (cap_layer_volume_le hk u hδ hsδ))) hi

end Crossing.Contact
end
