module

public import Frontier.ProductConvergence
public import Frontier.AlignedCost

@[expose] public section

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K F D : Set (Model.X n)} {μ : Measure (Model.X n)}

variable {ι : Type*} {l : Filter ι} {A E : ι → Set (Model.X n)} {T : ι → Model.X n → Model.X n}

/-- Subprobability of the displacement law follows from compact
product tests and convergence of the total source masses. The candidate
limit law only needs to be locally finite. -/
theorem displacement_subprobability_of_products [l.NeBot] [IsLocallyFiniteMeasure μ]
    (hk : IsCompact K) (hkpos : 0 < volume.real K)
    (hv : Tendsto (fun j => volume.real (A j)) l (𝓝 (volume.real K)))
    (ha : ∀ j, volume (A j) ≠ ⊤)
    (hj : ∀ f g : Model.X n → ℝ, Continuous f → HasCompactSupport f →
      Continuous g → HasCompactSupport g →
      Tendsto (fun j => ∫ x in A j, f x * g (T j x - x)) l
        (𝓝 ((∫ x in K, f x) * ∫ u, g u ∂μ))) :
    μ univ ≤ 1 := by
  rw [MeasurableSet.univ.measure_eq_iSup_isCompact μ]
  refine iSup_le fun S => iSup_le fun _ => iSup_le fun hs => ?_
  obtain ⟨f,hf,_,hfc,hf'⟩ :=
    exists_continuous_one_zero_of_isCompact hk isClosed_empty (by simp)
  obtain ⟨g,hg,_,hgc,hg'⟩ :=
    exists_continuous_one_zero_of_isCompact hs isClosed_empty (by simp)
  have he : (∫ x in K, f x) = volume.real K := by
    calc
      _ = ∫ _x in K, (1:ℝ) := setIntegral_congr_fun hk.measurableSet fun _ hx => hf hx
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one]
  have hlim := hj f g f.continuous hfc g.continuous hgc
  rw [he] at hlim
  have hle : volume.real K * (∫ u, g u ∂μ) ≤ volume.real K := by
    refine le_of_tendsto_of_tendsto hlim hv (Eventually.of_forall ?_)
    intro j
    have : IsFiniteMeasure (volume.restrict (A j)) :=
      ⟨by rw [restrict_apply_univ]; exact (ha j).lt_top⟩
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    have hbound : ∀ᵐ x ∂volume.restrict (A j), ‖f x * g (T j x-x)‖ ≤ 1 := by
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hf' _).1 (hg' _).1)]
      exact (mul_le_of_le_one_left (hg' _).1 (hf' _).2).trans (hg' _).2
    simpa only [Measure.real, one_mul,restrict_apply_univ] using
      norm_integral_le_of_norm_le_const hbound
  have hle' : (∫ u, g u ∂μ) ≤ 1 :=
    (mul_le_mul_iff_right₀ hkpos).mp (by rw [mul_one]; exact hle)
  apply (ENNReal.toReal_le_toReal hs.measure_ne_top ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_one]
  change μ.real S ≤ 1
  rw [← integral_indicator_one hs.measurableSet]
  refine le_trans (integral_mono ?_ (g.continuous.integrable_of_hasCompactSupport hgc) ?_) hle'
  · exact (integrable_indicator_iff hs.measurableSet).mpr
      (integrableOn_const (C := (1:ℝ)) hs.measure_ne_top)
  · intro u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu]
      exact (hg hu).symm.le
    · rw [indicator_of_notMem hu]
      exact (hg' u).1

/-- Paper I §10.1. A nonzero local target limit, transport identities
and product convergence imply a single translation and convergence
of the truncated displacement cost at its center. The displacement
law only needs to be locally finite at input. -/
theorem aligned_cost_of_local_products [l.NeBot] [IsLocallyFiniteMeasure μ]
    (hk : IsCompact K) (hd : IsCompact D) (ha : ∀ j, A j ⊆ D)
    (ht : ∀ j, AEMeasurable (T j) (volume.restrict (A j)))
    (hp : ∀ j, (volume.restrict (A j)).map (T j) = volume.restrict (E j))
    (he : ∀ j, MeasurableSet (E j)) (hf : MeasurableSet F)
    (hl : ∀ S : Set (Model.X n), IsCompact S →
      Tendsto (fun j => volume (symmDiff (E j) F ∩ S)) l (𝓝 0))
    (hj : ∀ f g : Model.X n → ℝ, Continuous f → HasCompactSupport f →
      Continuous g → HasCompactSupport g →
      Tendsto (fun j => ∫ x in A j, f x * g (T j x - x)) l
        (𝓝 ((∫ x in K, f x) * ∫ u, g u ∂μ)))
    (hkpos : 0 < volume.real K) (hfpos : 0 < volume F)
    (hv : ∀ j, volume (A j) = volume K) :
    ∃ u, μ = Measure.dirac u ∧ F =ᵐ[volume] ((fun x => x+u) '' K) ∧
      DisplacementProductLimit A T l K u ∧
      Tendsto (fun j => ∫ x in A j, min 1 (‖T j x - x - u‖^2)) l (𝓝 0) := by
  have hv' : Tendsto (fun j => volume.real (A j)) l (𝓝 (volume.real K)) := by
    simp_rw [Measure.real, hv]
    exact tendsto_const_nhds
  have hm := displacement_subprobability_of_products hk hkpos hv'
    (fun j => (hv j).trans_ne hk.measure_ne_top) hj
  obtain ⟨u,hu,huf,hlim⟩ := displacement_dirac_of_products hm hk hd ha ht hp he hf hl hj hkpos hfpos
  have h : DisplacementProductLimit A T l K u := hlim
  exact ⟨u,hu,huf,h,h.trunc_tendsto hk hv ht⟩


end Crossing.Contact
end
