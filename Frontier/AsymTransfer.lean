module

public import Frontier.GlobalDrops
public import Frontier.SlopeTight

@[expose] public section

/-! Two-sided stability of the translation infimum in moving domains.
No minimizing translation is chosen. -/
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E K F S : Set (Model.X n)}

theorem asymmetry_nonneg (K E : Set (Model.X n)) : 0 ≤ Model.asymmetry K E :=
  Real.sInf_nonneg (by rintro x ⟨a,rfl⟩; exact ENNReal.toReal_nonneg)

theorem asymmetry_le_shift (K E : Set (Model.X n)) (a : Model.X n) :
    Model.asymmetry K E ≤ volume.real (symmDiff E ((fun x => x+a) '' K)) := by
  apply csInf_le
  · exact ⟨0, by rintro x ⟨u,rfl⟩; exact ENNReal.toReal_nonneg⟩
  exact ⟨a,rfl⟩

theorem asymmetry_transfer_le (hk : IsCompact K) (hs : IsCompact S)
    (he : volume E ≠ ⊤) (hf : volume F ≠ ⊤) :
    Model.asymmetry K E ≤ volume.real (symmDiff E F) + Model.asymmetry S F +
      volume.real (symmDiff S K) := by
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf ⟨_,0,rfl⟩ ?_
  rintro b ⟨a,rfl⟩
  let T : Model.X n → Model.X n := fun x => x + a
  have hi : Function.Injective T := fun _ _ h => add_right_cancel h
  have hfin : volume (T '' S) ≠ ⊤ := (hs.image (continuous_id.add_const a)).measure_lt_top.ne
  have h1 := measureReal_symmDiff_le (μ := volume) (s := E) (t := F) (T '' K) he hf
  have h2 := measureReal_symmDiff_le (μ := volume) (s := F) (t := T '' S) (T '' K) hf hfin
  have heq : volume.real (symmDiff (T '' S) (T '' K)) = volume.real (symmDiff S K) := by
    rw [← image_symmDiff hi]
    exact congrArg ENNReal.toReal (volume_translated (hs.measurableSet.symmDiff hk.measurableSet) a)
  rw [heq] at h2
  have h0 : Model.asymmetry K E ≤ volume.real (symmDiff E (T '' K)) := asymmetry_le_shift K E a
  change _ ≤ volume.real (symmDiff F (T '' S))
  linarith only [h0,h1,h2]

theorem asymmetry_tendsto {F S : ℕ → Set (Model.X n)}
    (hk : IsCompact K) (hs : ∀ i, IsCompact (S i))
    (he : volume E ≠ ⊤) (hf : ∀ i, volume (F i) ≠ ⊤)
    (ht : Tendsto (fun i => volume (symmDiff (F i) E)) atTop (𝓝 0))
    (hu : Tendsto (fun i => volume (symmDiff (S i) K)) atTop (𝓝 0)) :
    Tendsto (fun i => Model.asymmetry (S i) (F i)) atTop (𝓝 (Model.asymmetry K E)) := by
  have hx : Tendsto (fun i => volume.real (symmDiff (F i) E)) atTop (𝓝 0) := by
    simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hy : Tendsto (fun i => volume.real (symmDiff (S i) K)) atTop (𝓝 0) := by
    simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (f := fun i => ‖Model.asymmetry (S i) (F i) - Model.asymmetry K E‖)
    (g := fun i => volume.real (symmDiff (F i) E) + volume.real (symmDiff (S i) K)) ?_ ?_)
  · intro i
    rw [Real.norm_eq_abs, abs_le]
    have h1 := asymmetry_transfer_le hk (hs i) he (hf i)
    have h2 := asymmetry_transfer_le (hs i) hk (hf i) he
    rw [symmDiff_comm E] at h1
    rw [symmDiff_comm K] at h2
    constructor <;> linarith only [h1,h2]
  · simpa only [zero_add] using hx.add hy

end Crossing.Contact
end
