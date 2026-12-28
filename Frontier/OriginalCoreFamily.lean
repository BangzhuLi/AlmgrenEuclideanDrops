import Frontier.OriginalCoreGraph
import Frontier.OriginalDefect
import Frontier.StationaryPair
import Frontier.OriginalTraceBound
import Frontier.WeakStationaryFamily
import Frontier.CollarInverse
import Frontier.OriginalTransport
import Frontier.WeakChart

/-! A median-type square estimate from the exact graph loss.
All constants are chosen before the target or its shift. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {K E : Set (Model.X n)} {u p T : Model.X n → Model.X n}
  {φ ψ β J : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L B : ℝ≥0} {r b s C A M : ℝ}

variable {V Ω : Set (Model.X n)} {R m : ℝ}

theorem original_core_square_data (hn : 1 ≤ n)
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hm : 0 < m) (b : ℝ)
    (hΩ : IsOpen Ω) (hVΩ : closure V ⊆ Ω)
    (hV : MeasurableSet V) (hvb : Bornology.IsBounded V) (hv : Convex ℝ V)
    (hpos : volume V ≠ 0) (hrΩ : ∀ y ∈ Ω, ‖y‖ ≤ R) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {K E : Set (Model.X n)} {u T : Model.X n → Model.X n}
      {φ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
      {L : ℝ≥0} {t : Model.X n},
      let p := slope (envelope K) u 0
      let q := gradient (dualValue φ)
      let X := T ∘ q
      let F := (fun y => y+t) ⁻¹' E
      let d := reducedInverseDeficit K E p (dualValue φ) H U
        (fun x => (radius (envelope K) u x)⁻¹)
      Model.body K → K ⊆ closedBall 0 r → Supports (envelope K) u K →
      LipschitzOnWith L u K → Model.finitePerimeter E → volume E ≠ ⊤ →
      OriginalTransport K E p T φ H U →
      IntegrableOn (weightedInverseTrace p H (fun x => (radius (envelope K) u x)⁻¹)) K volume →
      (∀ᵐ x ∂volume.restrict K, inverseCost (p x) (fderiv ℝ p x) ≤ m) →
      (∀ᵐ y ∂volume.restrict E, y - t ∈ Ω → ‖q y‖ ≤ b) →
      ∃ z : Model.X n, ‖z‖ ≤ R+r ∧
        IntegrableOn (fun y => ‖y-X (y+t)-z‖^2) (V ∩ F) volume ∧
        (∫ y in V ∩ F, ‖y-X (y+t)-z‖^2) ≤ C*d := by
  obtain ⟨χ,a,s,ha,hχ,hflat⟩ := exists_slope_cut n b
  obtain ⟨C,hC⟩ := exists_slope_control n (heightScale r) ha s
  obtain ⟨G,M,hG⟩ := exists_core_clamp n (r+R)
  let W₀ := 8 * mixedPoincareConstant n R (R+r) * weakMixedFactor n
  let A₀ := originalCoreCost n r b m C M
  refine ⟨|W₀*A₀|+1, by positivity,?_⟩
  intro K E u T φ H U L t p q X F d hk hrK hu hl he hvol ht hg htr hb
  have hd := ht.toZeroScalePair.exact_defect hn hk hu hl he hvol hg
  have hw := ht.weak_core (d := d) hn hk hrK hu hl hd rfl he hvol
    hm htr hrΩ hb hC hχ hflat hG
  have hT := ht.inverse_lip_height hn hk hrK hu hl
  have hX : Measurable X := hT.continuous.measurable.comp (gradient_measurable _)
  have ht' : Measurable (fun y : Model.X n => y+t) := measurable_id.add_const _
  have hB (y) (hy : y ∈ Ω ∩ F) : ‖y-X (y+t)‖ ≤ R+r :=
    (norm_sub_le _ _).trans (add_le_add (hrΩ _ hy.1)
      (mem_closedBall_zero_iff.mp (hrK (interior_subset (ht.inverse_range _)))))
  obtain ⟨z,hz,hi,hcost⟩ := quadraticWeakTest_collar_center
    (X := fun y => X (y+t)) (E := F) hw hΩ hVΩ hV hvb hv hpos hR
    (add_nonneg hR hr) (fun x hx => hrΩ x (hVΩ (subset_closure hx)))
    (he.1.preimage ht') (hX.comp ht') hB
  refine ⟨z,hz,hi,hcost.trans ?_⟩
  change W₀ * (A₀ * d) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one)) (add_nonneg hd.inverse_nonneg (integral_nonneg_of_ae hd.nonneg))

end Crossing.Contact
end

/-! Paper I 10.1 through the median estimate and landing of every
compact source core. The subsequence and preliminary shift are
chosen before the core. All maps refer to the same transport. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {K C : Set (Model.X n)}
  {S E : ℕ → Set (Model.X n)} {P T u : ℕ → Model.X n → Model.X n}
  {φ : ℕ → Model.X n → ℝ} {p : Model.X n → Model.X n}
  {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
  {L : ℕ → ℝ≥0} {b : ℕ → Model.X n} {r v : ℝ}

variable {f : ℕ → Model.X n → ℝ} {g : Model.X n → ℝ}
  {d : ℕ → ℝ} {P₀ m : ℝ}

/-- The shift and the inverse graph used to control the full
displacement need only be tested on V. -/
def OriginalCoreData (S E : Set (Model.X n)) (Y X : Model.X n → Model.X n)
    (t : Model.X n) (C V : Set (Model.X n)) (b d : ℝ) : Prop :=
  (∀ᵐ x ∂volume.restrict S, x ∈ C → Y x + -t ∈ V) ∧
  ∃ z : Model.X n,
    IntegrableOn (fun y => ‖y-X (y+t)-z‖^2) (V ∩ ((fun y => y+t) ⁻¹' E)) volume ∧
    (∫ y in V ∩ ((fun y => y+t) ⁻¹' E), ‖y-X (y+t)-z‖^2) ≤ b*d

theorem original_core_compactness
    (hn : 1 ≤ n) (hk₀ : Model.body K) {N : Model.X n → Model.X n}
    (hN : ∀ y w, Outer K y w → N y = w)
    (hvK : volume K = ENNReal.ofReal v)
    (hs : ∀ j, Model.body (S j))
    (hH : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hl : ∀ j, LipschitzOnWith (L j) (u j) (S j))
    (heq : ∀ j, P j = slope (envelope (S j)) (u j) 0)
    (ht : ∀ j, OriginalTransport (S j) (E j) (P j) (T j) (φ j) (H j) (U j))
    (hE : ∀ j, Model.adm v (E j)) (hpE : ∀ j, (Model.perimeter (E j)).toReal ≤ P₀)
    (hI : ∀ j, IntegrableOn (weightedInverseTrace (slope (envelope (S j)) (u j) 0)
      (H j) (fun x => (radius (envelope (S j)) (u j) x)⁻¹)) (S j) volume)
    (hdef : ∀ j, reducedInverseDeficit (S j) (E j) (P j) (dualValue (φ j)) (H j) (U j)
      (fun x => (radius (envelope (S j)) (u j) x)⁻¹) = d j)
    (hd : Tendsto d atTop (𝓝 0)) (hm' : 0 < m)
    (htrace : ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict (S j),
      inverseCost (P j x) (fderiv ℝ (P j) x) ≤ m) :
    ∃ (k : ℕ → ℕ) (t : ℕ → Model.X n), StrictMono k ∧
      DisplacementProductLimit (S ∘ k)
        (fun j x => gradient (φ (k j)) (P (k j) x) - t j) atTop K 0 ∧
      Tendsto (fun j => volume (symmDiff ((fun x => x + -t j) '' E (k j)) K))
        atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in S (k j),
        min 1 (‖gradient (φ (k j)) (P (k j) x) - t j - x‖^2)) atTop (𝓝 0) ∧
      ∀ C V Ω : Set (Model.X n), IsCompact C → C ⊆ V →
        V.Nonempty → IsOpen V → Convex ℝ V → closure V ⊆ Ω →
        IsOpen Ω → IsCompact (closure Ω) → closure Ω ⊆ interior K →
        ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop,
          OriginalCoreData (S (k j)) (E (k j)) (gradient (φ (k j)) ∘ P (k j))
            (T (k j) ∘ gradient (dualValue (φ (k j)))) (t j) C V B (d (k j)) := by
  have hvol (j) : volume (E j) ≠ ⊤ := (hE j).2.2.trans_ne ENNReal.ofReal_ne_top
  let J := fun j => weightedInverseTrace (P j) (H j)
      (fun x => (radius (envelope (S j)) (u j) x)⁻¹)
  have hD' (j) : TransportDefect (S j) (E j) (P j) (φ j) (dualValue (φ j)) (H j) (U j)
      (fun x => (radius (envelope (S j)) (u j) x)⁻¹) (J j) := by
    have h := ht j
    unfold J
    rw [heq j] at h ⊢
    exact h.toZeroScalePair.exact_defect hn (hs j) (hu j) (hl j) (hE j).2.1
      (hvol j) (hI j)
  have hrate := original_interior_displacement_rate hn hk₀ hN hs hH hu hl heq ht hE hpE
    hD' hdef
  obtain ⟨k,t,hk,hprod,hsym,hcost,hcore⟩ := original_aligned_family
    hn hk₀ hN hvK hs hH hu hl heq ht hE hpE hd hrate
  refine ⟨k,t,hk,hprod,hsym,hcost,?_⟩
  intro C V Ω hc hcV hne hV hcv hVΩ hΩ hcp hsub
  have hvΩ : V ⊆ Ω := subset_closure.trans hVΩ
  have hcK : C ⊆ interior K := hcV.trans (hvΩ.trans (subset_closure.trans hsub))
  have hland := collar_core_landing (A := S ∘ k)
    (T := fun j => gradient (φ (k j)) ∘ P (k j)) (t := t) hc hV hcV
    (hcore _ hc hcK).2.2.2
  obtain ⟨b,_,hgrad⟩ := (hcore _ hcp hsub).2.2.1
  obtain ⟨r,_,hr⟩ := bounded_of_hausdorff hk₀.1 (hk₀.2.2.mono interior_subset)
    (fun j => (hs j).1) (fun j => (hs j).2.2.mono interior_subset) hH
  obtain ⟨x,hx⟩ := (hs 0).2.2
  have hr' : 0 ≤ r :=
    (norm_nonneg x).trans (mem_closedBall_zero_iff.mp (hr 0 (interior_subset hx)))
  have hbΩ := hcp.isBounded.subset (show Ω ⊆ closure Ω from subset_closure)
  obtain ⟨R,hR⟩ := hbΩ.exists_norm_le
  obtain ⟨z,hz⟩ := hne
  have hR' := (norm_nonneg z).trans (hR _ (hvΩ hz))
  obtain ⟨B,hB,hb⟩ := original_core_square_data hn hr' hR' hm' b hΩ hVΩ hV.measurableSet
    (hbΩ.subset hvΩ) hcv (hV.measure_pos volume ⟨z,hz⟩).ne' hR
  refine ⟨B,hB,?_⟩
  filter_upwards [hland,hgrad,hk.tendsto_atTop.eventually htrace] with j hj hq htr
  refine ⟨hj,?_⟩
  have h := ht (k j)
  rw [heq (k j)] at h htr
  obtain ⟨w,_,hi,hb'⟩ := hb (t := t j) (hs _) (hr _) (hu _) (hl _) (hE _).2.1 (hvol _)
    h (hI _) htr (hq.2.mono fun _ hy hyΩ => hy (subset_closure hyΩ))
  have hde := hdef (k j)
  rw [heq (k j)] at hde
  exact ⟨w,hi,by rwa [← hde]⟩

end Crossing.Contact
end

/-! Core convergence for a stationary family. No extremality of the
limit, trace estimate, uniform Lipschitz constant on support fields,
or target bound enters as an assumption. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {K C : Set (Model.X n)}
  {S E : ℕ → Set (Model.X n)} {P T u : ℕ → Model.X n → Model.X n}
  {φ : ℕ → Model.X n → ℝ} {p : Model.X n → Model.X n}
  {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
  {L : ℕ → ℝ≥0} {b : ℕ → Model.X n} {r v : ℝ}

variable {f : ℕ → Model.X n → ℝ} {g : Model.X n → ℝ}
  {d : ℕ → ℝ} {P₀ m : ℝ}


variable {b₀ : ℕ → ℝ} {M : ℝ}

theorem stationary_core_of_integrability
    (hn : 1 ≤ n) (hk : Model.body K) {N : Model.X n → Model.X n}
    (hN : ∀ y w, Outer K y w → N y = w)
    (hvK : volume K = ENNReal.ofReal v)
    (hst : ∀ j, StationaryGeometry (f j) (S j) (b₀ j))
    (hcv : ∀ j, ConvexOn ℝ (S j) (f j))
    (hM : ∀ j y, y ∈ S j → b₀ j - f j y ≤ M)
    (hH : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hl : ∀ j, LipschitzOnWith (L j) (u j) (S j))
    (heq : ∀ j, P j = slope (envelope (S j)) (u j) 0)
    (ht : ∀ j, OriginalTransport (S j) (E j) (P j) (T j) (φ j) (H j) (U j))
    (hE : ∀ j, Model.adm v (E j)) (hpE : ∀ j, (Model.perimeter (E j)).toReal ≤ P₀)
    (hI : ∀ j, IntegrableOn (weightedInverseTrace (slope (envelope (S j)) (u j) 0)
      (H j) (fun x => (radius (envelope (S j)) (u j) x)⁻¹)) (S j) volume)
    (hdef : ∀ j, reducedInverseDeficit (S j) (E j) (P j) (dualValue (φ j)) (H j) (U j)
      (fun x => (radius (envelope (S j)) (u j) x)⁻¹) = d j)
    (hd : Tendsto d atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (t : ℕ → Model.X n), StrictMono k ∧
      DisplacementProductLimit (S ∘ k)
        (fun j x => gradient (φ (k j)) (P (k j) x) - t j) atTop K 0 ∧
      Tendsto (fun j => volume (symmDiff ((fun x => x + -t j) '' E (k j)) K))
        atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in S (k j),
        min 1 (‖gradient (φ (k j)) (P (k j) x) - t j - x‖^2)) atTop (𝓝 0) ∧
      ∀ τ : ℝ, 0 < τ →
        ∃ (V : Set (Model.X n)) (B : ℝ), IsOpen V ∧ 0 < B ∧ ∀ᶠ j in atTop,
          OriginalCoreData (S (k j)) (E (k j)) (gradient (φ (k j)) ∘ P (k j))
            (T (k j) ∘ gradient (dualValue (φ (k j)))) (t j)
            {x | signedSupport K x ≤ -τ} V B (d (k j)) := by
  have hs (j) := (hst j).1
  obtain ⟨x,hx⟩ := hk.2.2
  obtain ⟨a,ha,hi⟩ := hausdorff_moving_inball hk hs hH hx (tendsto_const_nhds (x := x))
  let m := |M| + (a/2)⁻¹
  have htr : ∀ᶠ j in atTop, ∀ᵐ y ∂volume.restrict (S j),
      inverseCost (P j y) (fderiv ℝ (P j) y) ≤ m := by
    filter_upwards [hi] with j hj
    rw [heq j]
    exact original_stationary_trace hn (hst j) (hcv j) (hM j) (hu j) (hl j) ha hj
  obtain ⟨k,t,hk',hz,hsy,hcost,hcore⟩ := original_core_compactness hn hk hN hvK
    hs hH hu hl heq ht hE hpE hI hdef hd (show 0 < m by unfold m; positivity) htr
  refine ⟨k,t,hk',hz,hsy,hcost,?_⟩
  intro τ hτ
  obtain ⟨τ',_,V₀,V,Ω,_,hle,hsub,hne,hv,ho,hV,hcl,_,_,hc,hint,⟨Q⟩⟩ :=
    exists_nested_slope_cover hn hk hτ
  have hsub' : {x | signedSupport K x ≤ -τ} ⊆ V₀ :=
    fun _ hy => hsub ((show signedSupport K _ ≤ -τ from hy).trans (neg_le_neg hle))
  have hsubΩ : V ⊆ Ω := by
    intro y hy
    obtain ⟨z,hz',hy'⟩ := mem_iUnion₂.mp (Q.covered hy)
    exact Q.inside z hz' (ball_subset_ball (half_le_self (Q.pos z hz').le) hy')
  have hcl' := closure_mono hsubΩ
  obtain ⟨B,hB,hh⟩ := hcore _ V₀ V (collar_core_compact hn hk hτ).1 hsub' hne ho hv
    hcl hV (hc.of_isClosed_subset isClosed_closure hcl') (hcl'.trans hint)
  exact ⟨V₀,B,ho,hB,hh⟩

theorem original_stationary_core
    (hn : 1 ≤ n) (hk : Model.body K) {N : Model.X n → Model.X n}
    (hN : ∀ y w, Outer K y w → N y = w)
    (hvK : volume K = ENNReal.ofReal v)
    (hst : ∀ j, StationaryGeometry (f j) (S j) (b₀ j))
    (hcv : ∀ j, ConvexOn ℝ (S j) (f j))
    (hM : ∀ j y, y ∈ S j → b₀ j - f j y ≤ M)
    (hH : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hl : ∀ j, LipschitzOnWith (L j) (u j) (S j))
    (heq : ∀ j, P j = slope (envelope (S j)) (u j) 0)
    (ht : ∀ j, OriginalTransport (S j) (E j) (P j) (T j) (φ j) (H j) (U j))
    (hE : ∀ j, Model.adm v (E j)) (hpE : ∀ j, (Model.perimeter (E j)).toReal ≤ P₀)
    (hD : ∀ j, OriginalDeficit (f j) (S j) (E j) (u j) (φ j) (H j) (U j))
    (hdef : ∀ j, reducedInverseDeficit (S j) (E j) (P j) (dualValue (φ j)) (H j) (U j)
      (fun x => (radius (envelope (S j)) (u j) x)⁻¹) = d j)
    (hd : Tendsto d atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (t : ℕ → Model.X n), StrictMono k ∧
      DisplacementProductLimit (S ∘ k)
        (fun j x => gradient (φ (k j)) (P (k j) x) - t j) atTop K 0 ∧
      Tendsto (fun j => volume (symmDiff ((fun x => x + -t j) '' E (k j)) K))
        atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in S (k j),
        min 1 (‖gradient (φ (k j)) (P (k j) x) - t j - x‖^2)) atTop (𝓝 0) ∧
      ∀ τ : ℝ, 0 < τ →
        ∃ (V : Set (Model.X n)) (B : ℝ), IsOpen V ∧ 0 < B ∧ ∀ᶠ j in atTop,
          OriginalCoreData (S (k j)) (E (k j)) (gradient (φ (k j)) ∘ P (k j))
            (T (k j) ∘ gradient (dualValue (φ (k j)))) (t j)
            {x | signedSupport K x ≤ -τ} V B (d (k j)) :=
  stationary_core_of_integrability hn hk hN hvK hst hcv hM hH hu hl heq ht hE hpE
    (fun j => (hD j).1) hdef hd

end Crossing.Contact
end

/-! The only missing datum between the interior estimate and the
truncated full displacement bound is the collar test on the source.
This interface isolates its contribution from the graph argument. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {K E V S : Set (Model.X n)}
  {u T : Model.X n → Model.X n} {d φ : Model.X n → ℝ}
  {δ b B C M : ℝ} {t : Model.X n}
  {H U : Model.X n → Model.X n →L[ℝ] Model.X n} {L : ℝ≥0}

/-- The collar field may be given in the original, unshifted coordinates. -/
theorem OriginalCoreData.to_collar
    (hn : 1 ≤ n) (hk : Model.body K) (he : MeasurableSet E)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L u K)
    (ht : OriginalTransport K E (slope (envelope K) u 0) T φ H U)
    (hv : MeasurableSet V)
    (hc : OriginalCoreData K E (gradient φ ∘ slope (envelope K) u 0)
      (T ∘ gradient (dualValue φ)) t S V M δ)
    (hd : AEStronglyMeasurable d (volume.restrict K))
    (hbd : ∀ᵐ x ∂volume.restrict K, |d x| ≤ B)
    (hpos : ∀ᵐ x ∂volume.restrict K, x ∉ S → b ≤ d x)
    (hw : WeightedDisplacementTest K (gradient φ ∘ slope (envelope K) u 0) d δ C) :
    HasAlignedCollarData K (gradient φ ∘ slope (envelope K) u 0) δ b B C M := by
  let p := slope (envelope K) u 0
  let X := fun y => T (gradient (dualValue φ) (y+t))
  let Y := fun x => gradient φ (p x) + -t
  let F := (fun z => z + t) ⁻¹' E
  have hy := (gradient_measurable φ).comp_aemeasurable
    (interior_slope_geometry hn hk hu hl).2.1
  have hF : F = (fun z => z + -t) '' E := by
    ext y
    exact ⟨fun h => ⟨y+t,h,by change y + t + -t = y; rw [add_assoc,add_neg_cancel,add_zero]⟩,by
      rintro ⟨z,hz,rfl⟩
      change z + -t + t ∈ E
      rwa [add_assoc,neg_add_cancel,add_zero]⟩
  have hp : (volume.restrict K).map Y = volume.restrict F := by
    rw [hF]
    have hq : Measurable (fun z => z + -t) := measurable_id.add_const _
    exact (AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hy).symm.trans
      (by rw [ht.push]; exact volume_restrict_translation he _)
  have hi : ∀ᵐ x ∂volume.restrict K, X (Y x) = x := by
    filter_upwards [ht.source_identity] with x hx
    unfold X Y
    rw [add_assoc,neg_add_cancel,add_zero]
    exact hx
  obtain ⟨hc',a,hI,hM⟩ := hc
  exact ⟨-t,a,X,F,V,S,d,hv,hp,hi,hc',hd,hbd,hpos,hw.translate (-t),hI,hM⟩

end Crossing.Contact
end

/-! Direct source integrability of the inverse cost. The lower metric
inequality dominates the entire weighted inverse trace by the regular
part of the inverse flux, without first using the forward estimate. -/
open Set Filter MeasureTheory MeasureTheory.Measure Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex Crossing.MetricOT
variable {n : ℕ} {K E : Set (Model.X n)} {u p T : Model.X n → Model.X n}
  {φ : Model.X n → ℝ} {H U : Model.X n → Model.X n →L[ℝ] Model.X n}
  {L₀ : ℝ≥0}

theorem original_inverse_domination
    {G N : Module.End ℝ (Model.X n)} {A : Model.X n →L[ℝ] Model.X n}
    {z : Model.X n} {b : ℝ} (hb : 0 < b)
    (hu : IsUnit G)
    (hL : LiMath.Geometry.StressMetric.Lower G ((fderiv ℝ normal z).toLinearMap * G) b)
    (hN : G * N = A.toLinearMap)
    (hs : A.toLinearMap.IsSymmetric) (hp : ∀ v, 0 ≤ inner ℝ (A v) v) :
    b * (LinearMap.trace ℝ (Model.X n) N - n) ≤ inverseCost z A := by
  let J := (fderiv ℝ normal z).toLinearMap
  have hl (w) : 0 ≤ inner ℝ ((J - b • Ring.inverse G) w) w := by
    have h := hL (Ring.inverse G w)
    have e : G (Ring.inverse G w) = w := by
      rw [← Module.End.mul_apply, Ring.mul_inverse_cancel G hu, Module.End.one_apply]
    simp only [Module.End.mul_apply,e] at h
    change 0 ≤ inner ℝ (J w - b • Ring.inverse G w) w
    rw [inner_sub_left,real_inner_smul_left,sub_nonneg]
    rw [real_inner_comm (Ring.inverse G w) w] at h
    exact h
  have htr := trace_test_nonneg _ A.toLinearMap hl hs hp
  have hA : Ring.inverse G * A.toLinearMap = N := by
    rw [← hN,← mul_assoc,Ring.inverse_mul_cancel G hu,one_mul]
  rw [sub_mul,smul_mul_assoc,hA,map_sub,map_smul,smul_eq_mul,sub_nonneg] at htr
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg n)) hb.le).trans htr

theorem ZeroScalePair.weighted_integrable
    (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (h : ZeroScalePair K E (slope (envelope K) u 0) φ H U) :
    let p := slope (envelope K) u 0
    let b := fun x => (radius (envelope K) u x)⁻¹
    IntegrableOn (weightedInverseTrace p H b) K volume ∧
    ∀ᵐ x ∂volume.restrict K, weightedInverseTrace p H b x ≤
      inverseCost (p x) (U (gradient φ (p x))) := by
  intro p b
  obtain ⟨_,hp,ha,hm₀,hg⟩ := interior_slope_geometry hn hk hu hl
  have hh := h.forward_hessian.filter_mono ha.ae_le
  have hd := hh
  rw [← h.backward] at hd
  have hm := ae_of_ae_map (gradient_measurable _).aemeasurable hd
  have hy := (hm.and h.right).mono fun _ h' => And.intro h'.1.1 h'.2
  obtain ⟨hiE,_,_⟩ := paired_inverse_perimeter hn he hv h.convex hy h.inverse_hessian
  have hY := (gradient_measurable φ).comp_aemeasurable hp
  let i := fun x => inverseCost (p x) (U (gradient φ (p x)))
  let r := fun y => inverseCost (gradient (dualValue φ) y) (U y)
  have hi' : Integrable r ((volume.restrict K).map (gradient φ ∘ p)) := by
    rw [h.push]
    exact hiE
  have heq : r ∘ (gradient φ ∘ p) =ᵐ[volume.restrict K] i := by
    filter_upwards [h.left] with x hx
    simp only [i,r,Function.comp_apply,p,hx]
  have hi : IntegrableOn i K volume := ((integrable_map_measure hi'.1 hY).mp hi').congr heq
  have hU := h.inverse_hessian
  rw [← h.push] at hU
  have hi₀ : ∀ᵐ x ∂volume.restrict K, x ∈ interior K := by
    rw [← interior_body_volume_eq hk]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hctrl : ∀ᵐ x ∂volume.restrict K,
      0 ≤ weightedInverseTrace p H b x ∧ weightedInverseTrace p H b x ≤ i x := by
    filter_upwards [hi₀,hg,h.jacobians,ae_of_ae_map hp hh,ae_of_ae_map hY hU] with x hx hG hJ hH hu'
    obtain ⟨hR,heq,_⟩ := interior_radius_normal hn hk hu hl hx
    have hlow := hG.2.2.2.2
    rw [heq] at hlow
    have happ := exact_applied_of_pair hG.1 hG.2.2.1 hG.2.1 hH hJ.1 hJ.2
      (inv_pos.mpr hR) hlow le_rfl
    obtain ⟨_,⟨N,_,h₂,h₃,_,h₄⟩,_⟩ := happ
    let G := (fderiv ℝ p x).toLinearMap
    have huG : IsUnit G := by
      have hz : Function.Injective G := by
        intro a b hab
        by_contra hne
        have h' := hG.2.1 (a-b) (sub_ne_zero.mpr hne)
        change 0 < inner ℝ (G (a-b)) (a-b) at h'
        rw [_root_.map_sub,hab,sub_self,inner_zero_left] at h'
        exact (lt_irrefl _) h'
      rw [LinearMap.isUnit_iff_ker_eq_bot]
      exact LinearMap.ker_eq_bot.mpr hz
    unfold weightedInverseTrace
    rw [adjTrace_eq_inverse hJ.1 h₂]
    refine ⟨by simpa only [Model.X,finrank_euclideanSpace_fin] using h₄.inverse,?_⟩
    rw [fderiv_comp x (normal_deriv _).differentiableAt hG.1] at hlow
    exact original_inverse_domination (z := p x) (inv_pos.mpr hR) huG hlow h₃ hu'.2.2.2.1
      (fun v => by rw [real_inner_comm]; exact hu'.2.2.1 v)
  have hb : AEMeasurable b (volume.restrict K) := by
    apply hm₀.congr
    filter_upwards [hi₀] with x hx
    exact congrArg Inv.inv (interior_radius_normal hn hk hu hl hx).2.1
  have hD : AEMeasurable (fun x => (H (p x)).comp (fderiv ℝ p x)) (volume.restrict K) := by
    have hcomp : Continuous (fun z : (Model.X n →L[ℝ] Model.X n) ×
        (Model.X n →L[ℝ] Model.X n) => z.1.comp z.2) :=
      continuous_fst.clm_comp continuous_snd
    exact hcomp.measurable.comp_aemeasurable
      ((h.forward_field.comp_aemeasurable hp).prodMk (measurable_fderiv ℝ p).aemeasurable)
  have hmeas : AEMeasurable (weightedInverseTrace p H b) (volume.restrict K) :=
    hb.mul (((continuous_adjTrace _).measurable.comp_aemeasurable hD).sub aemeasurable_const)
  exact ⟨hi.mono_nonneg hmeas.aestronglyMeasurable (hctrl.mono fun _ hx => hx.1)
      (hctrl.mono fun _ hx => hx.2),hctrl.mono fun _ hx => hx.2⟩

theorem ZeroScalePair.core_defect
    (hn : 1 ≤ n) (hk : Model.body K)
    (hu : Supports (envelope K) u K) (hl : LipschitzOnWith L₀ u K)
    (he : Model.finitePerimeter E) (hv : volume E ≠ ⊤)
    (h : ZeroScalePair K E (slope (envelope K) u 0) φ H U) :
    let p := slope (envelope K) u 0
    let b := fun x => (radius (envelope K) u x)⁻¹
    TransportDefect K E p φ (dualValue φ) H U b (weightedInverseTrace p H b) :=
  h.exact_defect hn hk hu hl he hv (h.weighted_integrable hn hk hu hl he hv).1

end Crossing.Contact
end

/-! The unbounded target needs no moment in the core step. -/
open Set Filter MeasureTheory Metric LiMath.Analysis
open scoped Topology RealInnerProductSpace NNReal ENNReal ContDiff
noncomputable section
namespace Crossing.Contact
open Crossing.Jacobian Crossing.Alex OAI.WeakMTWTransport
variable {n : ℕ} {K C : Set (Model.X n)}
  {S E : ℕ → Set (Model.X n)} {P T u : ℕ → Model.X n → Model.X n}
  {φ : ℕ → Model.X n → ℝ} {p : Model.X n → Model.X n}
  {H U : ℕ → Model.X n → Model.X n →L[ℝ] Model.X n}
  {L : ℕ → ℝ≥0} {b : ℕ → Model.X n} {r v : ℝ}

variable {f : ℕ → Model.X n → ℝ} {g : Model.X n → ℝ}
  {d : ℕ → ℝ} {P₀ m : ℝ}


variable {b₀ : ℕ → ℝ} {M : ℝ}


theorem original_stationary_core_general
    (hn : 1 ≤ n) (hk : Model.body K) {N : Model.X n → Model.X n}
    (hN : ∀ y w, Outer K y w → N y = w)
    (hvK : volume K = ENNReal.ofReal v)
    (hst : ∀ j, StationaryGeometry (f j) (S j) (b₀ j))
    (hcv : ∀ j, ConvexOn ℝ (S j) (f j))
    (hM : ∀ j y, y ∈ S j → b₀ j - f j y ≤ M)
    (hH : Tendsto (fun j => hausdorffDist (S j) K) atTop (𝓝 0))
    (hu : ∀ j, Supports (envelope (S j)) (u j) (S j))
    (hl : ∀ j, LipschitzOnWith (L j) (u j) (S j))
    (heq : ∀ j, P j = slope (envelope (S j)) (u j) 0)
    (ht : ∀ j, OriginalTransport (S j) (E j) (P j) (T j) (φ j) (H j) (U j))
    (hE : ∀ j, Model.adm v (E j)) (hpE : ∀ j, (Model.perimeter (E j)).toReal ≤ P₀)
    (hdef : ∀ j, reducedInverseDeficit (S j) (E j) (P j) (dualValue (φ j)) (H j) (U j)
      (fun x => (radius (envelope (S j)) (u j) x)⁻¹) = d j)
    (hd : Tendsto d atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (t : ℕ → Model.X n), StrictMono k ∧
      DisplacementProductLimit (S ∘ k)
        (fun j x => gradient (φ (k j)) (P (k j) x) - t j) atTop K 0 ∧
      Tendsto (fun j => volume (symmDiff ((fun x => x + -t j) '' E (k j)) K))
        atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in S (k j),
        min 1 (‖gradient (φ (k j)) (P (k j) x) - t j - x‖^2)) atTop (𝓝 0) ∧
      ∀ τ : ℝ, 0 < τ →
        ∃ (V : Set (Model.X n)) (B : ℝ), IsOpen V ∧ 0 < B ∧ ∀ᶠ j in atTop,
          OriginalCoreData (S (k j)) (E (k j)) (gradient (φ (k j)) ∘ P (k j))
            (T (k j) ∘ gradient (dualValue (φ (k j)))) (t j)
            {x | signedSupport K x ≤ -τ} V B (d (k j)) := by
  refine stationary_core_of_integrability hn hk hN hvK hst hcv hM hH hu hl heq ht hE hpE
    ?_ hdef hd
  intro j
  have ht' := (ht j).toZeroScalePair
  rw [heq j] at ht'
  exact (ht'.weighted_integrable hn (hst j).1 (hu j) (hl j) (hE j).2.1
    ((hE j).2.2.trans_ne ENNReal.ofReal_ne_top)).1

end Crossing.Contact
end
