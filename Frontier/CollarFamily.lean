module

public import Frontier.CollarTruncation

@[expose] public section

/-! Paper I §10.1. Subsequence-local control implies one constant
uniform over a family, even at indices with zero loss. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact

variable {n : ℕ}

/-- Data on a single aligned source. The parameter t allows the shift
used to place a cube of positive target mass in a fixed position.
The data contain no bound on the full displacement integral. -/
def HasAlignedCollarData (K : Set (Model.X n)) (Y : Model.X n → Model.X n)
    (δ b B C M : ℝ) : Prop :=
  ∃ (t u : Model.X n) (X : Model.X n → Model.X n) (E V S : Set (Model.X n))
      (d : Model.X n → ℝ),
    MeasurableSet V ∧
    (volume.restrict K).map (fun x => Y x + t) = volume.restrict E ∧
    (∀ᵐ x ∂volume.restrict K, X (Y x + t) = x) ∧
    (∀ᵐ x ∂volume.restrict K, x ∈ S → Y x + t ∈ V) ∧
    AEStronglyMeasurable d (volume.restrict K) ∧
    (∀ᵐ x ∂volume.restrict K, |d x| ≤ B) ∧
    (∀ᵐ x ∂volume.restrict K, x ∉ S → b ≤ d x) ∧
    WeightedDisplacementTest K (fun x => Y x + t) d δ C ∧
    IntegrableOn (fun y => ‖y - X y - u‖ ^ 2) (V ∩ E) volume ∧
    (∫ y in V ∩ E, ‖y - X y - u‖ ^ 2) ≤ M * δ

/-- A single positive uniform constant follows if each sequence with
vanishing loss admits a subsequence with aligned collar data and
subsequence-dependent constants. This argument never divides by δ. -/
theorem uniform_truncation_of_collar_data {ι : Type*}
    {K : ι → Set (Model.X n)} {Y : ι → Model.X n → Model.X n} {δ : ι → ℝ}
    {v : ℝ} (hk : ∀ i, volume (K i) ≠ ⊤) (hv : ∀ i, volume.real (K i) ≤ v)
    (hy : ∀ i, AEMeasurable (Y i) (volume.restrict (K i)))
    (hδ : ∀ i, 0 ≤ δ i)
    (hseq : ∀ σ : ℕ → ι, Tendsto (fun j => δ (σ j)) atTop (𝓝 0) →
      ∃ b B C M : ℝ, 0 < b ∧ 0 ≤ B ∧
        ∃ᶠ j in atTop, HasAlignedCollarData (K (σ j)) (Y (σ j)) (δ (σ j)) b B C M) :
    ∃ L : ℝ, 0 < L ∧ ∀ i, ∃ u : Model.X n,
      (∀ w : Model.X n, (∫ x in K i, min 1 (‖Y i x-x-u‖ ^ 2)) ≤
        ∫ x in K i, min 1 (‖Y i x-x-w‖ ^ 2)) ∧
      (∫ x in K i, min 1 (‖Y i x-x-u‖ ^ 2)) ≤ L * δ i := by
  let J := fun i (u : Model.X n) => ∫ x in K i, min 1 (‖Y i x-x-u‖ ^ 2)
  have hmin (i) : ∃ u, ∀ w, J i u ≤ J i w := by
    have : IsFiniteMeasure (volume.restrict (K i)) :=
      ⟨by rw [restrict_apply_univ]; exact (hk i).lt_top⟩
    exact exists_truncated_shift ((hy i).sub aemeasurable_id).aestronglyMeasurable
  choose u hu using hmin
  have hbound (i) : J i (u i) ≤ v := by
    refine le_trans (integral_mono (trunc_displacement_integrable (hk i) (hy i) (u i))
      (integrableOn_const (C := (1:ℝ)) (hk i)) (fun _ => min_le_left _ _)) ?_
    rw [setIntegral_const,smul_eq_mul,mul_one]
    exact hv i
  suffices ∃ L : ℝ, 0 < L ∧ ∀ i, J i (u i) ≤ L * δ i by
    obtain ⟨L,hL,h⟩ := this
    exact ⟨L,hL,fun i => ⟨u i,hu i,h i⟩⟩
  by_contra h
  have bad (j : ℕ) : ∃ i, (j+1:ℝ) * δ i < J i (u i) := by
    by_contra! h'
    exact h ⟨(j+1:ℝ),by positivity,h'⟩
  choose σ hσ using bad
  have ht : Tendsto (fun j => δ (σ j)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun j : ℕ => (1:ℝ) / (j+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim' := hlim.const_mul v
    rw [mul_zero] at hlim'
    refine squeeze_zero (fun j => hδ _) ?_ hlim'
    intro j
    rw [mul_one_div, le_div_iff₀ (by positivity),mul_comm]
    exact (hσ j).le.trans (hbound _)
  obtain ⟨b,B,C,M,hb,hB,hdata⟩ := hseq σ ht
  obtain ⟨j₀,hj₀⟩ := exists_nat_gt (collarTruncBound b B C M)
  obtain ⟨j,hj,hlarge⟩ := (hdata.and_eventually (eventually_ge_atTop j₀)).exists
  obtain ⟨t,a,X,E,V,S,d,hV,hp,hi,hc,hd,hbd,hpos,htest,hmi,hm⟩ := hj
  have hy' : AEMeasurable (fun x => Y (σ j) x + t) (volume.restrict (K (σ j))) :=
    (hy _).add aemeasurable_const
  obtain ⟨w,_,hw⟩ := collar_trunc_minimum (hk _) hV hy' hp hi hc hb hB
    (hδ _) hd hbd hpos htest hmi hm (-t)
  simp only [add_neg_cancel_right] at hw
  have hL : collarTruncBound b B C M ≤ (j:ℝ)+1 := by
    have hj' : (j₀:ℝ) ≤ j := by exact_mod_cast hlarge
    linarith
  exact (not_le.mpr (hσ j)) ((hu _ w).trans (hw.trans (mul_le_mul_of_nonneg_right hL (hδ _))))


end Crossing.Contact
end
