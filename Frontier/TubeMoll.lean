module

public import Frontier.PotentialMoll
public import Frontier.LayerControl
public import LiMath.Analysis.StressDiv

@[expose] public section

open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology NNReal ContDiff
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsAddHaarMeasure]
  {F : X → X} {L : ℝ≥0} {p : X → ℝ} {h : ℝ}

/-- Differentiation under a compactly supported weighted average of a
Lipschitz vector field. The point x is arbitrary. Only the integration
variable has an exceptional null set, pulled back by the affine rescaling. -/
theorem moll_hasFDerivAt_integral (hF : LipschitzWith L F)
    (hp : Continuous p) (hs : HasCompactSupport p) (hh : h ≠ 0) (x : X) :
    Integrable (fun z => p z • fderiv ℝ F (x - h • z)) μ ∧
    HasFDerivAt (moll μ p F h) (∫ z, p z • fderiv ℝ F (x - h • z) ∂μ) x := by
  let G := fun y z : X => p z • F (y - h • z)
  let D := fun z => p z • fderiv ℝ F (x - h • z)
  have hi : Integrable p μ := hp.integrable_of_hasCompactSupport hs
  have hint (y : X) : Integrable (G y) μ :=
    (hp.smul (hF.continuous.comp (continuous_const.sub
      (continuous_id.const_smul h)))).integrable_of_hasCompactSupport hs.smul_right
  have hD : AEStronglyMeasurable D μ :=
    (hp.measurable.smul ((measurable_fderiv ℝ F).comp
      (continuous_const.sub (continuous_id.const_smul h)).measurable)).aestronglyMeasurable
  have hdiff : ∀ᵐ z ∂μ, HasFDerivAt (fun y => G y z) (D z) x := by
    have hd : ∀ᵐ z ∂μ, DifferentiableAt ℝ F (x - h • z) :=
      ae_affine_sub_smul (S := {y | DifferentiableAt ℝ F y}) hF.ae_differentiableAt x hh
    filter_upwards [hd] with z hz
    have hd' := hz.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (h • z))
    rw [ContinuousLinearMap.comp_id] at hd'
    exact hd'.const_smul (p z)
  have hbound (z y : X) : ‖G y z - G x z‖ ≤ (‖p z‖ * (L : ℝ)) * ‖y - x‖ := by
    unfold G
    rw [← smul_sub,norm_smul,mul_assoc,← dist_eq_norm,← dist_eq_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [dist_sub_right] using hF.dist_le_mul (y - h • z) (x - h • z)
  exact hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := G) (x₀ := x) (bound := fun z => ‖p z‖ * (L : ℝ)) (s := univ) univ_mem
    (fun y _ => (hint y).aestronglyMeasurable) (hint x) hD
    (Eventually.of_forall fun z y _ => hbound z y) (hi.norm.mul_const _) hdiff

/-- The operator-valued integral is Bochner integrable at each point. -/
theorem fderiv_moll_integral (hF : LipschitzWith L F)
    (hp : Continuous p) (hs : HasCompactSupport p) (hh : h ≠ 0) (x : X) :
    fderiv ℝ (moll μ p F h) x = ∫ z, p z • fderiv ℝ F (x - h • z) ∂μ :=
  (moll_hasFDerivAt_integral (μ := μ) hF hp hs hh x).2.fderiv

omit [μ.IsAddHaarMeasure] [BorelSpace X] in
private theorem traceDiv_of_moll_derivative {G : X → X} {x : X}
    (hi : Integrable (fun z => p z • fderiv ℝ F (x - h • z)) μ)
    (hd : HasFDerivAt G (∫ z, p z • fderiv ℝ F (x - h • z) ∂μ) x) :
    Integrable (fun z => p z * traceDiv F (x - h • z)) μ ∧
    traceDiv G x = ∫ z, p z * traceDiv F (x - h • z) ∂μ := by
  let T : (X →L[ℝ] X) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ X).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)
  have he : (fun z => p z * traceDiv F (x - h • z)) =
      fun z => T (p z • fderiv ℝ F (x - h • z)) := by
    funext z
    rw [map_smul,smul_eq_mul]
    rfl
  rw [he]
  refine ⟨T.integrable_comp hi,?_⟩
  change T (fderiv ℝ G x) = _
  rw [hd.fderiv,T.integral_comp_comm hi]

/-- The divergence of the average is the average of the a.e. divergence,
for every center and every nonzero scale. The kernel may change sign. -/
theorem traceDiv_moll_integral (hF : LipschitzWith L F)
    (hp : Continuous p) (hs : HasCompactSupport p) (hh : h ≠ 0) (x : X) :
    Integrable (fun z => p z * traceDiv F (x - h • z)) μ ∧
    traceDiv (moll μ p F h) x = ∫ z, p z * traceDiv F (x - h • z) ∂μ := by
  obtain ⟨hi,hd⟩ := moll_hasFDerivAt_integral (μ := μ) hF hp hs hh x
  exact traceDiv_of_moll_derivative hi hd

/-- A single even smooth probability kernel works at all scales. -/
theorem exists_even_smooth_unit_kernel (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∃ p : X → ℝ, ContDiff ℝ ∞ p ∧ Function.support p ⊆ ball 0 1 ∧
      (∀ z, 0 ≤ p z) ∧ (∫ z, p z ∂μ) = 1 ∧ ∀ z, p (-z) = p z := by
  let φ : ContDiffBump (0 : X) := ⟨1 / 2, 1, half_pos one_pos, half_lt_self one_pos⟩
  have hi : Integrable φ μ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hm : 0 < ∫ z, φ z ∂μ := by
    rw [integral_pos_iff_support_of_nonneg φ.nonneg' hi, φ.support_eq]
    exact measure_ball_pos μ 0 one_pos
  let p := fun z => φ z / ∫ z, φ z ∂μ
  have hs : Function.support p ⊆ Function.support φ := by
    unfold p
    rw [Function.support_div]
    exact Set.inter_subset_left
  refine ⟨p,φ.contDiff.div_const _,hs.trans φ.support_eq.subset,
    fun _ => div_nonneg φ.nonneg hm.le,?_,?_⟩
  · unfold p
    rw [integral_div,div_self hm.ne']
  · intro z
    unfold p
    rw [φ.neg]

open ContinuousLinearMap in
open scoped Convolution in
/-- Arbitrary continuous potentials become smooth at nonzero scale. -/
theorem potentialMoll_smooth {f : X → ℝ} (hf : Continuous f)
    (hp : ContDiff ℝ ∞ p) (hs : HasCompactSupport p) (hh : h ≠ 0) :
    ContDiff ℝ ∞ (potentialMoll μ p f h) := by
  let G := fun z : X => f (h • z)
  have hG : Continuous G := hf.comp (continuous_id.const_smul h)
  have he : potentialMoll μ p f h = fun x => (p ⋆[lsmul ℝ ℝ, μ] G) (h⁻¹ • x) := by
    funext x
    simp only [potentialMoll,convolution_def,lsmul_apply,G,smul_sub,
      smul_inv_smul₀ hh,smul_eq_mul]
  rw [he]
  have hconv : ContDiff ℝ ∞ (p ⋆[lsmul ℝ ℝ, μ] G) :=
    hs.contDiff_convolution_left _ hp hG.locallyIntegrable
  exact hconv.comp (contDiff_id.const_smul h⁻¹)

/-- A Lipschitz extension can be discarded in both the value and the
averaged derivative. Only a neighbourhood of the translated kernel matters. -/
theorem moll_hasFDerivAt_local {V : X → X} {U : Set X} {x : X}
    (hV : LipschitzWith L V) (ho : IsOpen U) (he : EqOn F V U)
    (hp : Continuous p) (hs : HasCompactSupport p) (hh : h ≠ 0)
    (hx : ∀ᶠ y in 𝓝 x, ∀ z, p z ≠ 0 → y - h • z ∈ U) :
    Integrable (fun z => p z • fderiv ℝ F (x - h • z)) μ ∧
    HasFDerivAt (moll μ p F h) (∫ z, p z • fderiv ℝ F (x - h • z) ∂μ) x := by
  have hval : moll μ p F h =ᶠ[𝓝 x] moll μ p V h := by
    filter_upwards [hx] with y hy
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : p z = 0
    · simp only [hz,zero_smul]
    · dsimp only
      rw [he (hy z hz)]
  have hD : (fun z => p z • fderiv ℝ F (x - h • z)) =
      fun z => p z • fderiv ℝ V (x - h • z) := by
    funext z
    by_cases hz : p z = 0
    · simp only [hz,zero_smul]
    · have hloc : F =ᶠ[𝓝 (x - h • z)] V :=
        (ho.eventually_mem (hx.self_of_nhds z hz)).mono fun _ hy => he hy
      rw [hloc.fderiv_eq]
  rw [hD]
  obtain ⟨hi,hd⟩ := moll_hasFDerivAt_integral (μ := μ) hV hp hs hh x
  exact ⟨hi,hd.congr_of_eventuallyEq hval⟩

variable {n : ℕ} {K : Set (Model.X n)} {r : ℝ}
    {k : Model.X n → ℝ} {x : Model.X n}

/-- Smooth convex approximants to the signed support function, with
the global gradient identity at every center, including outside the collar. -/
theorem signed_potentialMoll_smooth (hn : 1 ≤ n) (hk : Model.body K)
    (hp : ContDiff ℝ ∞ k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h) :
    let g := potentialMoll volume k (signedSupport K) h
    ContDiff ℝ ∞ g ∧ ConvexOn ℝ univ g ∧ LipschitzWith 1 g ∧
      gradient g = moll volume k (gradient (signedSupport K)) h := by
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  exact ⟨potentialMoll_smooth (continuous_signedSupport hn hk) hp hc hh.ne',
    (smooth_potential_moll (signedSupport_lipschitz hn hk) (signedSupport_convex hn hk)
      (hp.of_le (by norm_num)) hs hpos hm hh).2⟩

/-- The support of the translated kernel lies inside the open collar.
This stays true locally in the integration center. -/
theorem signed_moll_collar (hn : 1 ≤ n) (hk : Model.body K)
    (hs : Function.support k ⊆ ball 0 1) (hh : 0 < h)
    (hx : -(r/2) < signedSupport K x - h) :
    ∀ᶠ y in 𝓝 x, ∀ z, k z ≠ 0 → -(r/2) < signedSupport K (y - h • z) := by
  have hy : ∀ᶠ y in 𝓝 x, -(r/2) < signedSupport K y - h :=
    (isOpen_lt continuous_const ((continuous_signedSupport hn hk).sub
      continuous_const)).eventually_mem hx
  filter_upwards [hy] with y hyt
  intro z hz
  have hb : ‖z‖ < 1 := by simpa using hs hz
  have hd := lipschitzWith_iff_norm_sub_le.mp (signedSupport_lipschitz hn hk) y (y - h • z)
  rw [Real.norm_eq_abs, NNReal.coe_one,one_mul,sub_sub_cancel,norm_smul,
    Real.norm_of_nonneg hh.le] at hd
  linarith only [hyt,(abs_le.mp hd).2,mul_lt_mul_of_pos_left hb hh]

/-- Integrability and the pointwise Hessian formula at every center
whose translated kernel fits into the rolling collar. -/
theorem signed_moll_hessian (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hp : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h)
    (hx : -(r/2) < signedSupport K x - h) :
    let N := gradient (signedSupport K)
    let Y := gradient (potentialMoll volume k (signedSupport K) h)
    Integrable (fun z => k z • fderiv ℝ N (x - h • z)) volume ∧
    HasFDerivAt Y (∫ z, k z • fderiv ℝ N (x - h • z)) x := by
  have he := (smooth_potential_moll (signedSupport_lipschitz hn hk)
    (signedSupport_convex hn hk) hp hs hpos hm hh).2.2.2
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  obtain ⟨L,V,hV,hN⟩ := norm_extension_collar hn hk hr hroll
  let U := {y | -(r/2) < signedSupport K y}
  have ho : IsOpen U := isOpen_lt continuous_const (continuous_signedSupport hn hk)
  have hNV : EqOn (gradient (signedSupport K)) V U := fun y hy => (hN y hy).symm
  dsimp only
  rw [he]
  exact moll_hasFDerivAt_local hV ho hNV hp.continuous hc hh.ne'
    (signed_moll_collar hn hk hs hh hx)

/-- In the collar, the scalar mollification has Laplacian equal to
the weighted ambient signed mean. This holds at every center. -/
theorem signed_moll_laplacian (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hp : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h)
    (hx : -(r/2) < signedSupport K x - h) :
    let Y := gradient (potentialMoll volume k (signedSupport K) h)
    Integrable (fun z => k z * signedMean K (x - h • z)) volume ∧
    Model.divField Y x = ∫ z, k z * signedMean K (x - h • z) := by
  intro Y
  obtain ⟨hi,hd⟩ := signed_moll_hessian hn hk hr hroll hp hs hpos hm hh hx
  simp only [signedMean,divField_eq_traceDiv]
  exact traceDiv_of_moll_derivative hi hd

/-- A uniform operator bound for the full Hessian, independent of the
smoothing scale and of the chosen global Lipschitz extension. -/
theorem signed_moll_hessian_bound (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hp : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h)
    (hx : -(r/2) < signedSupport K x - h) :
    ‖fderiv ℝ (gradient (potentialMoll volume k (signedSupport K) h)) x‖ ≤ 2/r := by
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi : Integrable k volume := hp.continuous.integrable_of_hasCompactSupport hc
  let U := {y | -(r/2) < signedSupport K y}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_signedSupport hn hk)
  have hl : LipschitzOnWith (Real.toNNReal (2/r)) (gradient (signedSupport K)) U := by
    rw [lipschitzOnWith_iff_norm_sub_le,Real.coe_toNNReal _ (by positivity)]
    exact (signed_collar hn hk hr hroll).2.2
  obtain ⟨_,hd⟩ := signed_moll_hessian hn hk hr hroll hp hs hpos hm hh hx
  rw [hd.fderiv]
  calc
    _ ≤ ∫ z, k z * (2/r) := by
      apply norm_integral_le_of_norm_le (hi.mul_const _)
      refine Eventually.of_forall fun z => ?_
      rw [norm_smul,Real.norm_of_nonneg (hpos z)]
      by_cases hz : k z = 0
      · rw [hz,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ (hpos z)
      have hy : x - h • z ∈ U := (signed_moll_collar hn hk hs hh hx).self_of_nhds z hz
      have hle := norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hy) hl
      rwa [Real.coe_toNNReal _ (by positivity)] at hle
    _ = _ := by rw [integral_mul_const,hm,one_mul]

variable {g : Model.X n → ℝ} {a C : ℝ}

open scoped Pointwise in
/-- Local Lipschitz control of the potential on the whole fixed tube. -/
theorem signed_moll_tube_lipschitz (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r) (hg : LocallyLipschitz g) :
    ∃ L : ℝ≥0, LipschitzOnWith L g {y | |signedSupport K y| < r/4} := by
  let D := K + closedBall (0 : Model.X n) (r/4)
  have hc : IsCompact D := hk.1.add (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  refine ⟨B,hB.mono ?_⟩
  intro y hy
  change |signedSupport K y| < r/4 at hy
  have h : -(r/2) < signedSupport K y := by linarith only [hr,(abs_lt.mp hy).1]
  have hp : normalFoot K y ∈ K := hk.1.isClosed.closure_subset
    (frontier_subset_closure (normalFoot_collar hn hk hr hroll h).1)
  refine ⟨_,hp,y - normalFoot K y,?_,by abel⟩
  have hu := ((signed_collar hn hk hr hroll).2.1 y h).1
  rw [mem_closedBall,dist_zero_right,normalFoot,sub_sub_cancel,norm_smul,hu,
    mul_one,Real.norm_eq_abs]
  exact hy.le

/-- A volume-a.e. residual in a fixed tube gives a pointwise error bound
for the Laplacian of each smoothed level function at every admissible center. -/
theorem signed_moll_euler_bound (hn : 1 ≤ n) (hk : Model.body K)
    (hr : 0 < r) (hroll : InnerSpheres K r)
    (hg : LipschitzOnWith L g {y | |signedSupport K y| < r/4})
    (hC : 0 ≤ C)
    (he : ∀ᵐ y ∂volume.restrict {y | |signedSupport K y| < r/4},
      |signedMean K y + g y - a| ≤ C * |signedSupport K y|)
    (hp : ContDiff ℝ 2 k) (hs : Function.support k ⊆ ball 0 1)
    (hpos : ∀ z, 0 ≤ k z) (hm : ∫ z, k z = 1) (hh : 0 < h)
    (hx : |signedSupport K x| + h < r/4) :
    let Y := gradient (potentialMoll volume k (signedSupport K) h)
    |Model.divField Y x + g x - a| ≤ C * (|signedSupport K x| + h) + (L : ℝ) * h := by
  intro Y
  have hx' : -(r/2) < signedSupport K x - h := by
    linarith only [hr,hx,neg_le_abs (signedSupport K x)]
  have hxc : x ∈ {y | |signedSupport K y| < r/4} := by
    change |signedSupport K x| < r/4
    linarith only [hx,hh]
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (hs.trans ball_subset_closedBall)
  have hi : Integrable k volume := hp.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨hiM,hM⟩ := signed_moll_laplacian hn hk hr hroll hp hs hpos hm hh hx'
  have he' := (ae_restrict_iff' (isOpen_lt (continuous_signedSupport hn hk).abs
    (continuous_const (y := r/4))).measurableSet).mp he
  have ha : ∀ᵐ z ∂volume, |signedSupport K (x - h • z)| < r/4 →
      |signedMean K (x - h • z) + g (x - h • z) - a| ≤ C * |signedSupport K (x - h • z)| :=
    ae_affine_sub_smul (S := {y | |signedSupport K y| < r/4 →
      |signedMean K y + g y - a| ≤ C * |signedSupport K y|}) he' x hh.ne'
  let B := C * (|signedSupport K x| + h) + (L : ℝ) * h
  have hid : Model.divField Y x + g x - a =
      ∫ z, k z * (signedMean K (x - h • z) + (g x - a)) := by
    simp only [mul_add]
    rw [integral_add hiM (hi.mul_const _),integral_mul_const,hm,one_mul]
    exact (congrArg (fun v => v + g x - a) hM).trans (by ring)
  rw [hid,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, k z * B := by
      apply norm_integral_le_of_norm_le (hi.mul_const _)
      filter_upwards [ha] with z hz
      rw [norm_mul,Real.norm_of_nonneg (hpos z),Real.norm_eq_abs]
      by_cases hz' : k z = 0
      · rw [hz',zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ (hpos z)
      let y := x - h • z
      have hb : ‖z‖ < 1 := by simpa using hs hz'
      have hxy : ‖x - y‖ ≤ h := by
        unfold y
        rw [sub_sub_cancel,norm_smul,Real.norm_of_nonneg hh.le]
        simpa using (mul_lt_mul_of_pos_left hb hh).le
      have hd := lipschitzWith_iff_norm_sub_le.mp (signedSupport_lipschitz hn hk) x y
      rw [Real.norm_eq_abs,NNReal.coe_one,one_mul] at hd
      have hy : |signedSupport K y| ≤ |signedSupport K x| + h := by
        apply abs_le.mpr
        constructor
        · linarith only [hxy,(abs_le.mp hd).2,neg_le_abs (signedSupport K x)]
        · linarith only [hxy,(abs_le.mp hd).1,le_abs_self (signedSupport K x)]
      have hy' := hy.trans_lt hx
      have hg' := lipschitzOnWith_iff_norm_sub_le.mp hg hxc (show y ∈
        {z | |signedSupport K z| < r/4} from hy')
      rw [Real.norm_eq_abs] at hg'
      have hres : |signedMean K y + g y - a| ≤ C * (|signedSupport K x| + h) :=
        (hz hy').trans (mul_le_mul_of_nonneg_left hy hC)
      have hg'' := hg'.trans (mul_le_mul_of_nonneg_left hxy L.coe_nonneg)
      change |signedMean K y + (g x - a)| ≤ _
      rw [show signedMean K y + (g x - a) = (signedMean K y + g y - a) +
        (g x - g y) by ring]
      exact (abs_add_le _ _).trans (add_le_add hres hg'')
    _ = _ := by rw [integral_mul_const,hm,one_mul]

end Crossing.Contact
end
