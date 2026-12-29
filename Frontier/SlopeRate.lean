module

public import Frontier.UniformRoot

@[expose] public section

/-! A one-scale estimate in the moving metric. At zero budget the free
Young parameter tends to zero, without division by the square root of zero. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Crossing.Contact

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {j h f u : X → ℝ} {d L a b p V C M : ℝ}

theorem integral_root_budget (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hj : Integrable j μ) (hh : Integrable h μ)
    (hj₀ : ∀ᵐ x ∂μ, 0 ≤ j x) (hh₀ : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hd : (∫ x, j x ∂μ) ≤ d) (hp : (∫ x, h x ∂μ) ≤ p) (hv : μ.real Set.univ ≤ V) :
    let G := fun x => rootControl L (a * j x) (b * h x)
    Integrable G μ ∧ (∫ x, G x ∂μ) ≤ ((4*L+1) * a + (b*p + V)) * Real.sqrt d := by
  intro G
  have hm : AEStronglyMeasurable G μ := by
    have hc : Continuous (fun t : ℝ × ℝ => rootControl L (a * t.1) (b * t.2)) := by
      unfold rootControl
      fun_prop
    exact hc.comp_aestronglyMeasurable (hj.1.prodMk hh.1)
  have he : ∀ᵐ x ∂μ, ‖G x‖ ≤ 4 * Real.sqrt (L * (a * j x) * (b * h x)) +
      2 * Real.sqrt (a * j x) := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (rootControl_nonneg _ _ _)]
    exact le_rfl
  have hi {t} (ht : 0 < t) := integral_sqrt_error_le hL (hj.const_mul a) (hh.const_mul b)
    (hj₀.mono fun _ hx => mul_nonneg ha hx) (hh₀.mono fun _ hx => mul_nonneg hb hx) hm he ht
  have hbound {t} (ht : 0 < t) : (∫ x, G x ∂μ) ≤
      (4*L+1) / t * (a*d) + t * (b*p + V) := by
    refine (integral_mono (hi ht).1 (hi ht).1.norm fun x => by rw [Real.norm_eq_abs]; exact le_abs_self _).trans
      ((hi ht).2.trans ?_)
    rw [integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hd ha) (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp hb) hv) ht.le)
  refine ⟨(hi zero_lt_one).1,?_⟩
  have hd' := (integral_nonneg_of_ae hj₀).trans hd
  rcases hd'.eq_or_lt with rfl|hdpos
  · rw [Real.sqrt_zero,mul_zero]
    have hlim : Tendsto (fun t : ℝ => t * (b*p + V)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq,zero_mul] using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))).mul_const (b*p+V)
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [mul_zero,zero_add] using hbound (show 0 < t from ht)
  have hs := Real.sqrt_pos.mpr hdpos
  refine (hbound hs).trans_eq ?_
  rw [add_mul]
  rw [mul_comm _ (b*p+V)]
  congr 1
  rw [div_mul_eq_mul_div,div_eq_iff hs.ne']
  calc
    _ = (4*L+1) * (a*(Real.sqrt d)^2) := by rw [Real.sq_sqrt hd']
    _ = _ := by ring

end Crossing.Contact
end
