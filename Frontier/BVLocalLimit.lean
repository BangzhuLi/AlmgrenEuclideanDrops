module

public import Frontier.BVLocalSelection

@[expose] public section

/-! Transfer of local mass and local L¹ convergence along the selected
subsequence. Every finite-measure window is allowed. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {E : ℕ → Set (Model.X n)} {F D : Set (Model.X n)} {r c : ℝ}

/-- Local volume convergence on every fixed finite-measure window. -/
theorem bv_local_mass_tendsto (hm : ∀ j, MeasurableSet (E j)) (hf : MeasurableSet F)
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E j ↔ x ∈ F) (hd : volume D ≠ ⊤) :
    Tendsto (fun j => volume.real (E j ∩ D)) atTop (𝓝 (volume.real (F ∩ D))) := by
  let I := fun A : Set (Model.X n) => A.indicator (fun _ => (1:ℝ))
  have hi := integrableOn_const (C := (1:ℝ)) hd
  have he (A : Set (Model.X n)) (hA : MeasurableSet A) :
      volume.real (A ∩ D) = ∫ x in D, I A x := by
    unfold I
    rw [setIntegral_indicator hA,setIntegral_const,smul_eq_mul,mul_one,inter_comm]
  simp_rw [he _ (hm _),he _ hf]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun j => (hi.indicator (hm j)).aestronglyMeasurable) hi ?_ ?_
  · intro j
    apply Eventually.of_forall
    intro x
    exact (norm_indicator_le_norm_self _ _).trans_eq norm_one
  filter_upwards [ae_restrict_of_ae hae] with x hx
  exact (tendsto_indicator_const_apply_iff_eventually atTop (1:ℝ) x).mpr hx

/-- The local L¹ distance is exactly a symmetric-difference volume. -/
theorem bv_indicator_diff_mass (hf : MeasurableSet F) {G : Set (Model.X n)}
    (hg : MeasurableSet G) (D : Set (Model.X n)) :
    (∫ x in D, ‖G.indicator (fun _ => (1:ℝ)) x - F.indicator (fun _ => (1:ℝ)) x‖) =
      volume.real (symmDiff G F ∩ D) := by
  have he : (fun x => ‖G.indicator (fun _ => (1:ℝ)) x - F.indicator (fun _ => (1:ℝ)) x‖) =
      (symmDiff G F).indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ G <;> by_cases hy : x ∈ F <;> simp [hx,hy,mem_symmDiff]
  rw [he,setIntegral_indicator (hg.symmDiff hf),setIntegral_const,smul_eq_mul,mul_one,inter_comm]

theorem bv_local_indicator_tendsto (hm : ∀ j, MeasurableSet (E j)) (hf : MeasurableSet F)
    (hae : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E j ↔ x ∈ F) (hd : volume D ≠ ⊤) :
    Tendsto (fun j => ∫ x in D,
      ‖(E j).indicator (fun _ => (1:ℝ)) x - F.indicator (fun _ => (1:ℝ)) x‖)
        atTop (𝓝 0) := by
  have ha : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ symmDiff (E j) F ↔ x ∈ (∅ : Set (Model.X n)) := by
    filter_upwards [hae] with x hx
    filter_upwards [hx] with j hj
    simp [mem_symmDiff,hj]
  have ht := bv_local_mass_tendsto (fun j => (hm j).symmDiff hf) MeasurableSet.empty ha hd
  simp only [empty_inter,measureReal_empty] at ht
  simp_rw [bv_indicator_diff_mass hf (hm _)]
  exact ht

/-- Local compactness with one subsequence for all windows, even if the
ambient volumes of the individual sets are not finite. -/
theorem bv_local_subsequence
    (hc : ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
      volume.real (closedBall (0 : Model.X n) R ∩ (E j \ E k)) ≤ ε)
    (hm : ∀ j, MeasurableSet (E j)) :
    ∃ (φ : ℕ → ℕ) (F : Set (Model.X n)), StrictMono φ ∧ MeasurableSet F ∧
      (∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E (φ j) ↔ x ∈ F) ∧
      ∀ D : Set (Model.X n), volume D ≠ ⊤ →
        Tendsto (fun j => ∫ x in D,
          ‖(E (φ j)).indicator (fun _ => (1:ℝ)) x - F.indicator (fun _ => (1:ℝ)) x‖)
            atTop (𝓝 0) := by
  obtain ⟨φ,G,hφ,hG,ha⟩ := bv_ae_local_subsequence hc hm
  exact ⟨φ,G,hφ,hG,ha,fun _ hd => bv_local_indicator_tendsto
    (fun j => hm (φ j)) hG ha hd⟩

/-- The quantitative mass lower bound on a fixed ball survives in the
limit. In particular non-vanishing does not require global tightness. -/
theorem bv_local_subsequence_pos
    (hc : ∀ R ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
      volume.real (closedBall (0 : Model.X n) R ∩ (E j \ E k)) ≤ ε)
    (hm : ∀ j, MeasurableSet (E j))
    (hc0 : 0 < c) (hb : ∀ j, c ≤ volume.real (E j ∩ ball 0 r)) :
    ∃ (φ : ℕ → ℕ) (F : Set (Model.X n)), StrictMono φ ∧ MeasurableSet F ∧
      0 < volume F ∧ c ≤ volume.real (F ∩ ball 0 r) ∧
      (∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∈ E (φ j) ↔ x ∈ F) ∧
      ∀ D : Set (Model.X n), volume D ≠ ⊤ →
        Tendsto (fun j => ∫ x in D,
          ‖(E (φ j)).indicator (fun _ => (1:ℝ)) x - F.indicator (fun _ => (1:ℝ)) x‖)
            atTop (𝓝 0) := by
  obtain ⟨φ,G,hφ,hG,ha,hl⟩ := bv_local_subsequence hc hm
  have hlim := bv_local_mass_tendsto (D := ball 0 r)
    (fun j => hm (φ j)) hG ha measure_ball_lt_top.ne
  have hbound := ge_of_tendsto' hlim (fun j => hb (φ j))
  have hpos := (ENNReal.toReal_pos_iff.mp (hc0.trans_le hbound)).1
  exact ⟨φ,G,hφ,hG,hpos.trans_le (measure_mono inter_subset_left),hbound,ha,hl⟩

end Crossing.Contact
end
