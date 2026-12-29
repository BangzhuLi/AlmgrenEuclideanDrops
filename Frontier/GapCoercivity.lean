module

public import Frontier.GapSelection
public import Frontier.RealizedAlignment

@[expose] public section

/-! Qualitative stability modulo translations at fixed volume and bounded
perimeter. The radius of the small-gap neighborhood is uniform in E.
No support bound, common moment bound or finite potential integral is required. -/
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K : Set (Model.X n)} {g : Model.X n → ℝ} {v ε : ℝ}

theorem gap_small_asymmetry_of_perimeter
    (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g) (hm : Model.convexMin g v K)
    (B : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ E : Set (Model.X n), Model.adm v E → IntegrableOn id E →
      (Model.perimeter E).toReal ≤ B → Model.gap g K E < ρ → Model.asymmetry K E < ε := by
  by_contra! h
  let η := fun j : ℕ => 1 / ((j:ℝ)+1)
  have hη (j) : 0 < η j := by unfold η; positivity
  have hη' : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose E he hi hp hg' hfar using fun j => h (η j) (hη j)
  choose S F d hs hlo hhi hF hpF hb hr hd hcost hnear using fun j =>
    moment_defect_selection hn hv hg hm (he j) (hi j) (hη j)
  have hP (j) : (Model.perimeter (F j)).toReal ≤ B + 1 := by
    have hle : η j ≤ 1 := by
      unfold η
      rw [div_le_iff₀ (by positivity),one_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg j)
    exact (hpF j).trans (add_le_add (hp j) hle)
  have hlim : Tendsto d atTop (𝓝 0) := by
    have ht := hη'.const_mul 4
    rw [mul_zero] at ht
    exact squeeze_zero hd (fun j => by linarith only [hcost j,hg' j]) ht
  obtain ⟨k,t,hk,ht⟩ := defect_realized_compactness (by omega : 1 ≤ n) hv hg hm hs hη'
    (fun j => (hη j).le) hlo hhi hF hP hb hr hlim
  have hzero := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hzero
  obtain ⟨j,hj,hj'⟩ := (((hη'.comp hk.tendsto_atTop).eventually
    (gt_mem_nhds (half_pos hε))).and (hzero.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hd₁ : volume.real (symmDiff (E (k j)) (F (k j))) < ε/2 := by
    rw [symmDiff_comm]
    exact (hnear _).trans hj
  have hd₂ := (asymmetry_le_shifted_volume hm.1 (hF (k j)).2.1.1 (t j)).trans_lt hj'
  have hh := asymmetry_transfer_le hm.1.1 hm.1.1
    ((he (k j)).2.2.trans_ne ENNReal.ofReal_ne_top)
    ((hF (k j)).2.2.trans_ne ENNReal.ofReal_ne_top)
  rw [show symmDiff K K = (∅ : Set (Model.X n)) from symmDiff_self K,measureReal_empty,add_zero] at hh
  linarith only [hfar (k j),hh,hd₁,hd₂]

end Crossing.Contact
end
