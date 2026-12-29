module

public import Frontier.MomentGap
public import Frontier.AsymTransfer
public import Frontier.ReplacementLimit

@[expose] public section

/-! Transfer a common coefficient from bounded targets to every finite
first moment, including infinite potential integral. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K E : Set (Model.X n)} {g : Model.X n → ℝ} {v c : ℝ}

/-- A general continuous error profile transfers with no loss of constant.
The source need not minimize anything, and g need not be coercive. -/
theorem gap_profile_of_bounded (hn : 2 ≤ n)
    (hg : ConvexOn ℝ univ g) (hk : IsCompact K) (hvol : volume K = ENNReal.ofReal v)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ F, Model.adm v F → Bornology.IsBounded F → f (Model.asymmetry K F) ≤ Model.gap g K F)
    (he : Model.adm v E) (hi : IntegrableOn id E) :
    f (Model.asymmetry K E) ≤ Model.gap g K E := by
  obtain ⟨η,_,_,_,hη,_,_,hη0,_⟩ := exists_seq_strictAnti_strictMono_tendsto (zero_lt_one (α := ℝ))
  choose R hR P hp hcost using fun j =>
    exists_moment_replacement hn hg hk he (he.2.2.trans hvol.symm) hi (hη j).1 (j:ℝ)
  let F := fun j => (E ∩ closedBall (0 : Model.X n) (R j)) ∪ P j
  have hRt : Tendsto R atTop atTop := tendsto_atTop_mono (fun j => (hR j).le) tendsto_natCast_atTop_atTop
  have hvE := he.2.2.trans_ne ENNReal.ofReal_ne_top
  have h := (outside_volume_tendsto he.2.1.1 hvE 0).comp hRt
  have hh := h.add h
  rw [zero_add] at hh
  have ht : Tendsto (fun j => volume (symmDiff (F j) E)) atTop (𝓝 0) :=
    hh.congr' (Eventually.of_forall fun j => (replacement_symmDiff (hp j)).symm)
  have hlim := asymmetry_tendsto (S := fun _ => K) hk (fun _ => hk)
    hvE (fun j => ((hp j).adm he).2.2.trans_ne ENNReal.ofReal_ne_top) ht (by simp)
  have hu : Tendsto (fun j => Model.gap g K E + 2 * η j) atTop (𝓝 (Model.gap g K E)) := by
    simpa only [mul_zero,add_zero] using (hη0.const_mul 2).const_add (Model.gap g K E)
  exact le_of_tendsto_of_tendsto' (hf.continuousAt.tendsto.comp hlim) hu
    (fun j => (hb (F j) ((hp j).adm he) (hp j).bound).trans (hcost j).le)

theorem gap_nonneg_first_moment (hn : 2 ≤ n) (hv : 0 < v) (hg : Model.potential g)
    (hm : Model.convexMin g v K) (he : Model.adm v E) (hi : IntegrableOn id E) :
    0 ≤ Model.gap g K E := by
  apply gap_profile_of_bounded hn hg.1 hm.1.1 hm.2.1 (f := fun _ => 0) continuous_const _ he hi
  intro F hF hb
  apply convex_min_gap_nonneg hn hv hg hm hF
  rw [energy_eq_real_bounded hF.2.1 hb hg]
  exact EReal.coe_lt_top _

/-- Equivalence of the two global formulations of Theorem 1.2 for
a fixed body and coefficient. This does not assert existence of c. -/
theorem measurable_energy_iff_first_moment_gap (hn : 2 ≤ n) (hv : 0 < v)
    (hg : Model.potential g) (hk : Model.body K) (hvol : volume K = ENNReal.ofReal v) :
    (∀ E, MeasurableSet E → volume E = ENNReal.ofReal v →
      Model.energy g K + (Model.bregman g K E : EReal) +
        ((c * (Model.asymmetry K E)^2 : ℝ) : EReal) ≤ Model.energy g E) ↔
    ∀ E, Model.adm v E → IntegrableOn id E → c * (Model.asymmetry K E)^2 ≤ Model.gap g K E := by
  have hK : Model.finitePerimeter K := ⟨hk.1.measurableSet,body_perimeter_lt_top hk⟩
  constructor
  · intro h E he hi
    apply gap_profile_of_bounded hn hg.1 hk.1 hvol (f := fun a => c*a^2)
      (by fun_prop) _ he hi
    intro F hF hb
    have hfin : Model.energy g F < ⊤ := by
      rw [energy_eq_real_bounded hF.2.1 hb hg]
      exact EReal.coe_lt_top _
    exact (energy_asymmetry_iff_gap hg hk.1 hK hF.2.1 (hF.2.2.trans hvol.symm) hfin).mp
      (h F hF.2.1.1 hF.2.2)
  · intro h E he hE
    rcases eq_or_lt_of_le (le_top : Model.energy g E ≤ ⊤) with ht | hf
    · exact energy_asymmetry_of_top ht
    have hper : Model.finitePerimeter E := ⟨he,perimeter_lt_top_of_energy_lt_top hf⟩
    have hm := hE.trans_ne ENNReal.ofReal_ne_top
    have hi := integrableOn_id_of_potential hg hm ((energy_lt_top_iff_integrableOn hper hm hg).mp hf)
    exact (energy_asymmetry_iff_gap hg hk.1 hK hper (hE.trans hvol.symm) hf).mpr
      (h E ⟨hv,hper,hE⟩ hi)

end Crossing.Contact
end
