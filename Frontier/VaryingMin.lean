import Frontier.VaryingBounds
import Frontier.ConvexSelection

/-! Paper I §6. Selection takes place before fixing any target.
There is no smoothness assumption on any of the potentials. -/
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {v : ℝ} {S : ℕ → Set (Model.X n)} {K : Set (Model.X n)}
  {g : Model.X n → ℝ} {f : ℕ → Model.X n → ℝ}

/-- The energy and the bulk integral have finite limits.
Subtract in the reals and then return to nonnegative perimeter measures. -/
theorem varying_perimeter_of_energy (hg : Model.potential g) (hk : Model.body K)
    (hs : ∀ j, Model.body (S j))
    (hd : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (he : Tendsto (fun j => Model.energy g (S j)) atTop (𝓝 (Model.energy g K))) :
    Tendsto (fun j => Model.perimeter (S j)) atTop (𝓝 (Model.perimeter K)) := by
  have hne : K.Nonempty := hk.2.2.mono interior_subset
  have hns := fun j => (hs j).2.2.mono interior_subset
  have ha := ae_membership_of_hausdorff hk.1 hne hk.2.1
    (fun j => (hs j).1) hns (fun j => (hs j).2.1) hd
  obtain ⟨R,hK,hS⟩ := bounded_of_hausdorff hk.1 hne (fun j => (hs j).1) hns hd
  have hc := hg.1.locallyLipschitz.continuous
  have hu : TendstoUniformlyOn (fun _ : ℕ => g) g atTop (closedBall (0 : Model.X n) R) := by
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
  have hi := varying_integral_of_membership hc (fun _ => hc) hu
    (fun j => (hs j).1.measurableSet) hk.1.measurableSet hS hK ha
  have ht : Tendsto (fun j => (Model.perimeter (S j)).toReal + ∫ x in S j, g x)
      atTop (𝓝 ((Model.perimeter K).toReal + ∫ x in K, g x)) := by
    apply EReal.tendsto_coe.mp
    rw [varying_body_energy_eq hg hk] at he
    exact he.congr' (Eventually.of_forall fun j => varying_body_energy_eq hg (hs j))
  have hp : Tendsto (fun j => (Model.perimeter (S j)).toReal)
      atTop (𝓝 (Model.perimeter K).toReal) := by
    simpa only [add_sub_cancel_right] using ht.sub hi
  have hl := ENNReal.tendsto_ofReal hp
  rw [ENNReal.ofReal_toReal (body_perimeter_lt_top hk).ne] at hl
  exact hl.congr' (Eventually.of_forall fun j =>
    ENNReal.ofReal_toReal (body_perimeter_lt_top (hs j)).ne)

/-- Target-independent selection for arbitrary convex coercive majorants
converging locally uniformly. Every member of the original family is in
one ball. Energy convergence holds without passing to the subsequence. -/
theorem varying_min_selection (hv : 0 < v) (hg : Model.potential g)
    (hf : ∀ j, Model.potential (f j)) (hdom : ∀ j x, g x ≤ f j x)
    (hu : ∀ R : ℝ, TendstoUniformlyOn f g atTop (closedBall 0 R))
    (hm : ∀ j, Model.convexMin (f j) v (S j)) :
    ∃ (R : ℝ) (φ : ℕ → ℕ) (K : Set (Model.X n)), 0 < R ∧
      (∀ j, S j ⊆ closedBall 0 R) ∧ StrictMono φ ∧ Model.convexMin g v K ∧
      K ⊆ closedBall 0 R ∧
      Tendsto (fun j => hausdorffDist (S (φ j)) K) atTop (𝓝 0) ∧
      Tendsto (fun j => volume (symmDiff (S (φ j)) K)) atTop (𝓝 0) ∧
      Tendsto (fun j => Model.energy (f j) (S j)) atTop (𝓝 (Model.energy g K)) ∧
      Tendsto (fun j => Model.energy g (S j)) atTop (𝓝 (Model.energy g K)) ∧
      Tendsto (fun j => Model.perimeter (S (φ j))) atTop (𝓝 (Model.perimeter K)) := by
  obtain ⟨R,hr,hR⟩ := varying_min_bounded hv hg hf hdom hu hm
  have hn := fun j => (hm j).1.2.2.mono interior_subset
  have hs := fun j => (hm j).1.1
  have hc := fun j => (hm j).1.2.1
  obtain ⟨φ,K,hφ,_,hk,hck,hK,ha⟩ :=
    convex_selection (isCompact_closedBall _ _) hn hs hc hR
  obtain ⟨hb,hvK,hdiff,hls⟩ := body_of_approximation (E := fun j => S (φ j)) hk hck
    (fun j => hs (φ j)) (fun j => hn (φ j)) (fun j => hc (φ j))
    hv (fun j => (hm (φ j)).2.1) ha
  have hmin := varying_min_of_liminf hg hf hdom hu hm hφ hb hvK
    (hls g hg.1.locallyLipschitz.continuous.measurable)
  obtain ⟨henergy,hfixed⟩ := varying_min_energies hg hf hdom hu hm hmin
  have hd := hausdorff_of_approximation (E := fun j => S (φ j)) ha
  refine ⟨R,φ,K,hr,hR,hφ,hmin,hK,hd,hdiff,henergy,hfixed,?_⟩
  exact varying_perimeter_of_energy (S := fun j => S (φ j)) hg hb
    (fun j => (hm (φ j)).1) hd (hfixed.comp hφ.tendsto_atTop)

end Crossing.Contact
end
