module

public import Frontier.PerimeterLSC
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K V : Set (Model.X n)} {E : ℕ → Set (Model.X n)}
  {g : Model.X n → ℝ}

/-- Convergence in the symmetric-difference metric ensures convergence
of the volumes even on an ambient space of infinite measure. -/
theorem volume_tendsto_of_symmDiff
    (hd : Tendsto (fun j => volume (symmDiff (E j) K)) atTop (𝓝 0)) :
    Tendsto (fun j => volume (E j)) atTop (𝓝 (volume K)) := by
  have hlow : Tendsto (fun j => volume K - volume (symmDiff (E j) K)) atTop (𝓝 (volume K)) := by
    simpa only [tsub_zero] using ENNReal.Tendsto.sub (tendsto_const_nhds (x := volume K))
      hd (Or.inr ENNReal.zero_ne_top)
  have hhigh : Tendsto (fun j => volume K + volume (symmDiff (E j) K)) atTop (𝓝 (volume K)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := volume K)).add hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun j => ?_) (fun j => ?_)
  · rw [symmDiff_comm]
    exact tsub_le_iff_right.mpr (tsub_le_iff_left.mp le_measure_symmDiff)
  · exact tsub_le_iff_left.mp le_measure_symmDiff

/-- Choose indices realizing the liminf before passing to a subsequence
with almost-everywhere convergence. -/
private theorem ae_subsequence_at_liminf {A : Type*} [CompleteLinearOrder A]
    [TopologicalSpace A] [OrderTopology A] [FirstCountableTopology A] (u : ℕ → A)
    (hd : Tendsto (fun j => volume (symmDiff (E j) K)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (u ∘ φ) atTop (𝓝 (liminf u atTop)) ∧
      ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E (φ j) ↔ x ∈ K := by
  have hi : TendstoInMeasure volume (fun j => (E j).indicator (fun _ => (1:ℝ))) atTop
      (K.indicator (fun _ => (1:ℝ))) := by
    apply tendstoInMeasure_iff_dist.mpr
    intro ε hε
    refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hd δ hδ] with j hj
    refine (measure_mono ?_).trans hj
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    rw [Set.mem_symmDiff]
    by_cases hxE : x ∈ E j
    · by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxE,indicator_of_mem hxK,dist_self] at hx
        exact (hε.not_ge hx).elim
      · exact Or.inl ⟨hxE,hxK⟩
    · by_cases hxK : x ∈ K
      · exact Or.inr ⟨hxK,hxE⟩
      · rw [indicator_of_notMem hxE,indicator_of_notMem hxK,dist_self] at hx
        exact (hε.not_ge hx).elim
  obtain ⟨ψ,hψ,hj⟩ := exists_seq_tendsto_liminf (u := u) (f := atTop)
  obtain ⟨θ,hθ,hae⟩ := (hi.comp hj).exists_seq_tendsto_ae
  refine ⟨ψ ∘ θ, hj.comp hθ.tendsto_atTop, hψ.comp hθ.tendsto_atTop, ?_⟩
  filter_upwards [hae] with x hx
  exact (tendsto_indicator_const_apply_iff_eventually atTop
    (As := fun j => E ((ψ ∘ θ) j)) (A := K) (1:ℝ) x).mp hx

/-- Local and global variational perimeter are lower semicontinuous
under convergence in volume of the symmetric difference. -/
theorem perimeterIn_le_liminf_of_symmDiff (V : Set (Model.X n)) (hk : MeasurableSet K)
    (he : ∀ j, MeasurableSet (E j))
    (hd : Tendsto (fun j => volume (symmDiff (E j) K)) atTop (𝓝 0)) :
    Model.perimeterIn K V ≤ liminf (fun j => Model.perimeterIn (E j) V) atTop := by
  obtain ⟨φ,_,ht,hae⟩ := ae_subsequence_at_liminf (fun j => Model.perimeterIn (E j) V) hd
  exact (perimeterIn_le_liminf_of_ae V hk (fun j => he (φ j)) hae).trans_eq ht.liminf_eq

theorem perimeter_le_liminf_of_symmDiff (hk : MeasurableSet K)
    (he : ∀ j, MeasurableSet (E j))
    (hd : Tendsto (fun j => volume (symmDiff (E j) K)) atTop (𝓝 0)) :
    Model.perimeter K ≤ liminf (fun j => Model.perimeter (E j)) atTop :=
  perimeterIn_le_liminf_of_symmDiff univ hk he hd

/-- No mass or energy bound on the sequence is needed. Finiteness of the
limiting volume ensures continuity of the real-valued mass correction. -/
theorem energy_le_liminf_of_symmDiff (hk : MeasurableSet K)
    (he : ∀ j, MeasurableSet (E j))
    (hd : Tendsto (fun j => volume (symmDiff (E j) K)) atTop (𝓝 0))
    (hv : volume K ≠ ⊤) (hg : Measurable g) :
    Model.energy g K ≤ liminf (fun j => Model.energy g (E j)) atTop := by
  obtain ⟨φ,hφ,ht,hae⟩ := ae_subsequence_at_liminf (fun j => Model.energy g (E j)) hd
  exact (energy_le_liminf_of_ae hk (fun j => he (φ j)) hae hv
    ((volume_tendsto_of_symmDiff hd).comp hφ) hg).trans_eq ht.liminf_eq

end Crossing.Contact
end
