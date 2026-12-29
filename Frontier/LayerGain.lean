module

public import Frontier.InnerComparison
public import Frontier.RollingNormal

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Pointwise
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E F : Set (Model.X n)} {g : Model.X n → ℝ} {a v w r R m : ℝ}

/-- Integrating a field that has a constant gain except in a controlled
transition layer. E, Q are disjoint; the layer S is inside Q. -/
theorem gain_of_layer {Y W : Model.X n → ℝ} {Q S : Set (Model.X n)}
    {a B : ℝ} (hk : IsCompact K) (hu : E ∪ Q = K) (hd : Disjoint E Q)
    (hem : MeasurableSet E) (hQ : MeasurableSet Q) (hS : MeasurableSet S) (hs : S ⊆ Q)
    (hw : Continuous W) (he : ∀ x ∈ E, W x = Y x)
    (hl : ∀ x ∈ S, a - B ≤ W x)
    (ho : ∀ x ∈ Q, x ∉ S → a ≤ W x) :
    (∫ x in E, Y x) + (a * volume.real Q - B * volume.real S) ≤
      ∫ x in K, W x := by
  have hE : E ⊆ K := by rw [← hu]; exact subset_union_left
  have hQ' : Q ⊆ K := by rw [← hu]; exact subset_union_right
  have hq : volume Q ≠ ⊤ := ((measure_mono hQ').trans_lt hk.measure_lt_top).ne
  have hwi : IntegrableOn W K := hw.continuousOn.integrableOn_compact hk
  have hy := hwi.mono_set hE
  have hwq := hwi.mono_set hQ'
  have hB : IntegrableOn (fun _ => B) Q := integrableOn_const hq
  have ha : IntegrableOn (fun _ => a) Q := integrableOn_const hq
  have him : IntegrableOn (fun x => a - S.indicator (fun _ => B) x) Q :=
    ha.sub (hB.indicator hS)
  have hle : (∫ x in Q, a - S.indicator (fun _ => B) x) ≤ ∫ x in Q, W x := by
    apply setIntegral_mono_on him hwq hQ
    intro x hx
    by_cases h : x ∈ S
    · simpa [h] using hl x h
    · simpa [h] using ho x hx h
  rw [integral_sub ha (hB.indicator hS),setIntegral_indicator hS,inter_eq_self_of_subset_right hs,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_comm _ a,mul_comm _ B] at hle
  have heq : (∫ x in E, W x) = ∫ x in E, Y x := by
    exact setIntegral_congr_fun hem he
  rw [← hu,setIntegral_union hd hQ hy hwq,heq]
  exact add_le_add le_rfl hle

end Crossing.Contact
end
