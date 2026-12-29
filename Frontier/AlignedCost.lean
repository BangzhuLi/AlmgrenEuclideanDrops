module

public import Frontier.SignedLayer
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-! Paper I, §10.1. Compactly supported tests suffice to control the cost
after recentering a displacement law. The source sets need not be
uniformly bounded and no moment bound on the transports is used. -/
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
namespace Crossing.Contact
variable {n : ℕ} {K S : Set (Model.X n)} {Y : Model.X n → Model.X n}
  {a : Model.X n}

theorem trunc_displacement_integrable (hs : volume S ≠ ⊤)
    (hy : AEMeasurable Y (volume.restrict S)) (a : Model.X n) :
    IntegrableOn (fun x => min 1 (‖Y x - x - a‖^2)) S volume := by
  apply (integrableOn_const (C := (1:ℝ)) hs).mono'
    (aemeasurable_const.min (((hy.sub aemeasurable_id).sub aemeasurable_const).norm.pow_const 2)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]
  exact min_le_left _ _

variable {ι : Type*} {l : Filter ι}
  {A : ι → Set (Model.X n)} {T : ι → Model.X n → Model.X n}

/-- Pairing convergence only against products of compactly supported
continuous functions, to the translate by `a` of the diagonal over `K`.
The second coordinate being tested is the displacement. -/
def DisplacementProductLimit (A : ι → Set (Model.X n)) (T : ι → Model.X n → Model.X n)
    (l : Filter ι) (K : Set (Model.X n)) (a : Model.X n) : Prop :=
  ∀ (f g : Model.X n → ℝ), Continuous f → HasCompactSupport f →
    Continuous g → HasCompactSupport g →
      Tendsto (fun j => ∫ x in A j, f x * g (T j x - x)) l
        (𝓝 (∫ x in K, f x * g a))

/-- Joint vague convergence to the translated diagonal suffices. -/
theorem displacementProductLimit_of_joint
    (h : ∀ F : Model.X n × Model.X n → ℝ, Continuous F → HasCompactSupport F →
      Tendsto (fun j => ∫ x in A j, F (x, T j x - x)) l
        (𝓝 (∫ x in K, F (x, a)))) :
    DisplacementProductLimit A T l K a := by
  intro f g hf hfc hg hgc
  refine h (fun z => f z.1 * g z.2) (by fun_prop) ?_
  apply HasCompactSupport.intro (hfc.isCompact.prod hgc.isCompact)
  rintro ⟨x,y⟩ hz
  by_cases hx : x ∈ tsupport f
  · have hy : y ∉ tsupport g := fun h' => hz ⟨hx,h'⟩
    simp [(notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds]
  · simp [(notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds]

/-- Truncated cost convergence using only equal total source mass
and a single compact product test. No tightness theorem is required. -/
theorem DisplacementProductLimit.trunc_tendsto (h : DisplacementProductLimit A T l K a)
    (hk : IsCompact K) (hv : ∀ j, volume (A j) = volume K)
    (ht : ∀ j, AEMeasurable (T j) (volume.restrict (A j))) :
    Tendsto (fun j => ∫ x in A j, min 1 (‖T j x - x - a‖^2)) l (𝓝 0) := by
  obtain ⟨f,hf,_,hfc,hf'⟩ :=
    exists_continuous_one_zero_of_isCompact hk isClosed_empty (by simp)
  let g := fun y : Model.X n => 1 - min 1 (‖y-a‖^2)
  have hg : Continuous g := by unfold g; fun_prop
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_closedBall a 1)
    intro y hy
    rw [mem_closedBall,dist_eq_norm] at hy
    have hle : 1 ≤ ‖y-a‖^2 := by nlinarith [lt_of_not_ge hy]
    exact sub_eq_zero.mpr (min_eq_left hle).symm
  have hlim := h f g f.continuous hfc hg hgc
  have he : (∫ x in K, f x * g a) = volume.real K := by
    calc
      _ = ∫ _x in K, (1:ℝ) := setIntegral_congr_fun hk.measurableSet (by
        intro x hx
        have hf1 : f x = 1 := hf hx
        simp [g,hf1])
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [he] at hlim
  have hlim' := hlim.const_sub (volume.real K)
  rw [sub_self] at hlim'
  refine squeeze_zero (fun j => integral_nonneg fun x => le_min zero_le_one (sq_nonneg _))
    (g := fun j => volume.real K - ∫ x in A j, f x * g (T j x - x)) ?_ hlim'
  intro j
  have hfA := (hv j).trans_ne hk.measure_ne_top
  have h1 := integrableOn_const (C := (1:ℝ)) hfA
  have hi := trunc_displacement_integrable hfA (ht j) a
  have hi' : IntegrableOn (fun x => g (T j x - x)) (A j) volume := h1.sub hi
  have hg0 (y : Model.X n) : 0 ≤ g y := sub_nonneg.mpr (min_le_left _ _)
  have hi'' : IntegrableOn (fun x => f x * g (T j x - x)) (A j) volume := by
    refine hi'.mono' (f.continuous.aestronglyMeasurable.mul hi'.aestronglyMeasurable) ?_
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (mul_nonneg (hf' x).1 (hg0 _))]
    exact mul_le_of_le_one_left (hg0 _) (hf' x).2
  have hle := integral_mono hi'' hi' (fun x => mul_le_of_le_one_left (hg0 _) (hf' x).2)
  unfold g at hle
  rw [integral_sub h1 hi,setIntegral_const,smul_eq_mul,mul_one,Measure.real,hv j] at hle
  exact (le_sub_comm).mp hle

end Crossing.Contact
end