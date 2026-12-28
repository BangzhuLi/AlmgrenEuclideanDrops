import Frontier.BoundedAlignment

/-! Weak convergence and translation can be taken on the same filter.
The common marginal is used only for the total mass. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Crossing.Contact.Alignment

theorem shiftGain_variation {V : Type*} [NormedAddCommGroup V] {X : Type*}
    (F : X → V) (x : X) (u v : V) :
    shiftGain F u x - shiftGain F v x ≤ 2 * ‖u-v‖ := by
  let f := fun t => min 1 ‖F x-t‖
  have hf (t) : 0 ≤ f t := le_min zero_le_one (norm_nonneg _)
  have h (t) : shiftGain F t x = 1 - f t^2 := by
    unfold f shiftGain
    rcases le_total 1 ‖F x-t‖ with a|a
    · rw [min_eq_left a,min_eq_left (by nlinarith : 1 ≤ ‖F x-t‖^2),one_pow]
    · rw [min_eq_right a,min_eq_right (by nlinarith [norm_nonneg (F x-t)] : ‖F x-t‖^2 ≤ 1)]
  have hd : f v - f u ≤ ‖u-v‖ := by
    have ha := norm_sub_norm_le (F x-v) (F x-u)
    rw [show F x-v-(F x-u) = u-v by abel] at ha
    unfold f
    rw [sub_le_iff_le_add,add_min]
    exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_left (norm_nonneg _)))
      ((min_le_right _ _).trans (by linarith only [ha]))
  have hu (t) : f t ≤ 1 := min_le_left _ _
  have ha := mul_le_mul_of_nonneg_right hd (add_nonneg (hf v) (hf u))
  rw [h u,h v]
  nlinarith only [ha,mul_le_mul_of_nonneg_left (add_le_add (hu v) (hu u)) (norm_nonneg (u-v))]

theorem shiftGain_integral_variation {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup V] {F : X → V} (hF : Continuous F)
    (μ : Measure X) [IsFiniteMeasure μ] (u v : V) :
    (∫ x, shiftGain F u x ∂μ) - (∫ x, shiftGain F v x ∂μ) ≤
      μ.real univ * (2 * ‖u-v‖) := by
  have hu := shiftGain_integrable (μ := μ) hF u
  have hv := shiftGain_integrable (μ := μ) hF v
  rw [← integral_sub hu hv]
  simpa only [Pi.sub_apply,integral_const,smul_eq_mul] using
    integral_mono (hu.sub hv) (integrable_const _) (fun x => shiftGain_variation F x u v)

variable {n : ℕ} {S : ℕ → Set (Model.X n)} {K E : Set (Model.X n)}
  {π : ℕ → FiniteMeasure (Model.X n × Model.X n)} {ν : FiniteMeasure (Model.X n × Model.X n)}
  {l : Filter ℕ} {u : ℕ → Model.X n} {t : Model.X n}

theorem planCost_tendsto (hp : ∀ j, Model.coupling (S j) E (π j))
    (hν : Model.coupling K E ν) (ht : Tendsto π l (𝓝 ν)) (hu : Tendsto u l (𝓝 t)) :
    Tendsto (fun j => planCost (π j).toMeasure (u j)) l (𝓝 (planCost ν.toMeasure t)) := by
  let F := fun z : Model.X n × Model.X n => z.2-z.1
  have hF : Continuous F := continuous_snd.sub continuous_fst
  let G := fun j v => ∫ z, shiftGain F v z ∂(π j).toMeasure
  let B := (volume E).toReal
  let e := fun j => B*(2*‖u j-t‖)
  have he : Tendsto e l (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using (((hu.sub_const t).norm.const_mul 2).const_mul B)
  have hg := shiftGain_limit hF ht t
  have ha : Tendsto (fun j => G j (u j)) l
      (𝓝 (∫ z, shiftGain F t z ∂ν.toMeasure)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hg.sub he)
      (by simpa only [add_zero] using hg.add he)
      (Eventually.of_forall fun j => ?_) (Eventually.of_forall fun j => ?_)
    · have hj := shiftGain_integral_variation hF (π j).toMeasure t (u j)
      rw [measureReal_def,constant_target_mass (hp j),norm_sub_rev] at hj
      exact sub_le_comm.mp hj
    · have hj := shiftGain_integral_variation hF (π j).toMeasure (u j) t
      rw [measureReal_def,constant_target_mass (hp j)] at hj
      exact (sub_le_iff_le_add'.mp hj)
  have h := ha.const_sub B
  unfold G at h
  simp_rw [shiftGain_eq hF,measureReal_def,fun j => constant_target_mass (hp j),
    constant_target_mass hν] at h
  simpa only [B,sub_sub_cancel,F,planCost] using h

end Crossing.Contact.Alignment
end
