import Frontier.VaryingIntegral
import Frontier.TightBodies

/-! Paper I §6. A single comparison body confines every minimizer.
Both energy limits then hold on the original sequence. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {v : ℝ} {S : ℕ → Set (Model.X n)} {K : Set (Model.X n)}
  {g : Model.X n → ℝ} {f : ℕ → Model.X n → ℝ}

/-- Pointwise domination gives the energy inequality even if the
normalizing infima in the definitions of the energies are different. -/
theorem varying_body_energy_mono {h : Model.X n → ℝ}
    (hg : Model.potential g) (hh : Model.potential h) (hdom : ∀ x, g x ≤ h x)
    (hk : Model.body K) :
    Model.energy g K ≤ Model.energy h K := by
  rw [varying_body_energy_eq hg hk, varying_body_energy_eq hh hk, EReal.coe_le_coe_iff]
  exact add_le_add_right (setIntegral_mono_on
    (hg.1.locallyLipschitz.continuous.continuousOn.integrableOn_compact hk.1)
    (hh.1.locallyLipschitz.continuous.continuousOn.integrableOn_compact hk.1)
    hk.1.measurableSet (fun x _ => hdom x)) _

/-- The zero-th body is a fixed admissible competitor for every potential.
No lower bound shared by the moduli of convexity is assumed. -/
theorem varying_min_bounded (hv : 0 < v) (hg : Model.potential g)
    (hf : ∀ j, Model.potential (f j)) (hdom : ∀ j x, g x ≤ f j x)
    (hu : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R))
    (hm : ∀ j, Model.convexMin (f j) v (S j)) :
    ∃ R : ℝ, 0 < R ∧ ∀ j, S j ⊆ closedBall 0 R := by
  obtain ⟨C,hC⟩ := (varying_body_real_energy hg hf hu (hm 0).1).bddAbove_range
  obtain ⟨R,hr,hR⟩ := potential_body_bound hg hv C
  refine ⟨R,hr,fun j => hR _ (hm j).1 (hm j).2.1 ?_⟩
  refine (varying_body_energy_mono hg (hf j) (hdom j) (hm j).1).trans ?_
  refine ((hm j).2.2 _ (hm 0).1 (hm 0).2.1).trans ?_
  rw [varying_body_energy_eq (hf j) (hm 0).1]
  exact EReal.coe_le_coe (hC (mem_range_self j))

/-- Every subsequential body limit of the correct volume minimizing
in the lower semicontinuity sense minimizes against every fixed body. -/
theorem varying_min_of_liminf {φ : ℕ → ℕ} (hg : Model.potential g)
    (hf : ∀ j, Model.potential (f j)) (hdom : ∀ j x, g x ≤ f j x)
    (hu : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R))
    (hm : ∀ j, Model.convexMin (f j) v (S j)) (hφ : StrictMono φ)
    (hk : Model.body K) (hvol : volume K = ENNReal.ofReal v)
    (hl : Model.energy g K ≤ liminf (fun j => Model.energy g (S (φ j))) atTop) :
    Model.convexMin g v K := by
  refine ⟨hk,hvol,?_⟩
  intro E hE hvE
  have ht : Tendsto (fun j => Model.energy (f (φ j)) E) atTop (𝓝 (Model.energy g E)) :=
    (varying_body_energy hg hf hu hE).comp hφ.tendsto_atTop
  refine hl.trans ((liminf_le_liminf (Eventually.of_forall fun j => ?_)).trans_eq ht.liminf_eq)
  exact (varying_body_energy_mono hg (hf (φ j)) (hdom (φ j)) (hm (φ j)).1).trans
    ((hm (φ j)).2.2 _ hE hvE)

/-- Once there is a limiting minimizer, a squeeze against this body
gives both energies along the full sequence, independently of the target. -/
theorem varying_min_energies (hg : Model.potential g)
    (hf : ∀ j, Model.potential (f j)) (hdom : ∀ j x, g x ≤ f j x)
    (hu : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R))
    (hm : ∀ j, Model.convexMin (f j) v (S j)) (hk : Model.convexMin g v K) :
    Tendsto (fun j => Model.energy (f j) (S j)) atTop (𝓝 (Model.energy g K)) ∧
      Tendsto (fun j => Model.energy g (S j)) atTop (𝓝 (Model.energy g K)) := by
  have hlo := fun j => hk.2.2 _ (hm j).1 (hm j).2.1
  have hmd := fun j => varying_body_energy_mono hg (hf j) (hdom j) (hm j).1
  have hhi := fun j => (hm j).2.2 _ hk.1 hk.2.1
  have ht := varying_body_energy hg hf hu hk.1
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun j => (hlo j).trans (hmd j)) hhi,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    hlo (fun j => (hmd j).trans (hhi j))⟩

end Crossing.Contact
end
