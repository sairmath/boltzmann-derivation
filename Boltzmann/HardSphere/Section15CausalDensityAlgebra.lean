module

public import Boltzmann.HardSphere.Section15CausalRawTransferIntegral
public import Boltzmann.Molecule.BareExtendedMeasurableQueryExtension

/-!
# Density algebra on the actual causal physical output fibers

Source: (3.4), Definition 4.3, (4.4) and Appendix A. The actual forward
null-image theorem removes the image of the ORIGINAL input disagreement
set. ONE output AE set then gives termwise equality at every true raw
preimage, simultaneously for all original-input multipliers. Addition
and subtraction use the separately proved absolute convergence theorem.
Zero density and the identity query are pointwise raw-sum identities.

The final estimate compares the separate literal E and causal T fibers
of the same restricted input density. It uses their independently proved
integral laws, not an assumed error bound or molecule enumeration. AE
certificate selection and finite histories remain explicit dynamical
inputs; no certificate is asserted at an exceptional initial state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal
noncomputable section

variable {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
  (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
  (realization : ModifiedDynamicsAERealization (d := d) (N := M.lineCount) epsilon
    (section15CausalHistoryGoverning reading Lambda Gamma))
  (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional) (query : ℝ≥0),
    (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite)

include hd he reading Lambda Gamma realization finiteHistory

/-- AE equality holds at EVERY actual preimage on one output AE set. -/
theorem section15_ae_causal_rawFiber_density_congr
    (query : ℝ≥0) (first second : Configuration d M.lineCount → ℝ)
    (equal : first =ᵐ[volume] second) :
    ∀ᵐ output ∂volume, ∀ initial,
      realization.flowMap query initial = output → first initial = second initial := by
  have disagreementNull : volume {initial | first initial ≠ second initial} = 0 :=
    ae_iff.mp equal
  have imageNull := realization.volume_flowMap_image_eq_zero_of_finiteCollisions
    hd he query (fun initial outside => finiteHistory initial outside query)
    {initial | first initial ≠ second initial} disagreementNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  intro initial preimage
  by_contra different
  exact outside ⟨initial, different, preimage⟩

/-- The same output AE set works for all multipliers, with no convergence
or integrability claim for an arbitrary weighted density. -/
theorem section15_ae_causal_rawFiber_weighted_sum_congr
    (query : ℝ≥0) (first second : Configuration d M.lineCount → ℝ)
    (equal : first =ᵐ[volume] second) :
    ∀ᵐ output ∂volume, ∀ multiplier : Configuration d M.lineCount → ℝ,
      (∑' initial : {initial // realization.flowMap query initial = output},
        multiplier initial.1 * first initial.1) =
      ∑' initial : {initial // realization.flowMap query initial = output},
        multiplier initial.1 * second initial.1 := by
  filter_upwards [realization.section15_ae_causal_rawFiber_density_congr
    hd he reading Lambda Gamma finiteHistory query first second equal] with output agree
  intro multiplier
  exact tsum_congr fun initial => congrArg (multiplier initial.1 * ·)
    (agree initial.1 initial.property)

/-- Literal signed raw transfers respect input AE equivalence. -/
theorem section15_ae_causal_rawFiber_transfer_congr
    (query : ℝ≥0) (first second : Configuration d M.lineCount → ℝ)
    (equal : first =ᵐ[volume] second) :
    (fun output => ∑' initial : {initial // realization.flowMap query initial = output},
      first initial.1) =ᵐ[volume]
    fun output => ∑' initial : {initial // realization.flowMap query initial = output},
      second initial.1 := by
  filter_upwards [realization.section15_ae_causal_rawFiber_density_congr
    hd he reading Lambda Gamma finiteHistory query first second equal] with output agree
  exact tsum_congr fun initial => agree initial.1 initial.property

/-- Addition is justified by the two independently proved absolutely
convergent actual fiber series. -/
theorem section15_ae_causal_rawFiber_transfer_add
    (query : ℝ≥0) (first second : Configuration d M.lineCount → ℝ)
    (firstIntegrable : Integrable first) (secondIntegrable : Integrable second) :
    ∀ᵐ output ∂volume,
      (∑' initial : {initial // realization.flowMap query initial = output},
        (first initial.1 + second initial.1)) =
      (∑' initial : {initial // realization.flowMap query initial = output}, first initial.1) +
      ∑' initial : {initial // realization.flowMap query initial = output}, second initial.1 := by
  filter_upwards
    [(realization.section15_causal_rawFiber_transfer_integrable_and_integral
      hd he reading Lambda Gamma finiteHistory query first firstIntegrable).1,
     (realization.section15_causal_rawFiber_transfer_integrable_and_integral
      hd he reading Lambda Gamma finiteHistory query second secondIntegrable).1]
    with output firstSum secondSum
  have firstNorm : Summable (fun initial :
      {initial // realization.flowMap query initial = output} => ‖first initial.1‖) := by
    simpa only [Real.norm_eq_abs] using firstSum
  have secondNorm : Summable (fun initial :
      {initial // realization.flowMap query initial = output} => ‖second initial.1‖) := by
    simpa only [Real.norm_eq_abs] using secondSum
  exact firstNorm.of_norm.tsum_add secondNorm.of_norm

/-- Subtraction retains both physical fiber index types literally. -/
theorem section15_ae_causal_rawFiber_transfer_sub
    (query : ℝ≥0) (first second : Configuration d M.lineCount → ℝ)
    (firstIntegrable : Integrable first) (secondIntegrable : Integrable second) :
    ∀ᵐ output ∂volume,
      (∑' initial : {initial // realization.flowMap query initial = output},
        (first initial.1 - second initial.1)) =
      (∑' initial : {initial // realization.flowMap query initial = output}, first initial.1) -
      ∑' initial : {initial // realization.flowMap query initial = output}, second initial.1 := by
  filter_upwards
    [(realization.section15_causal_rawFiber_transfer_integrable_and_integral
      hd he reading Lambda Gamma finiteHistory query first firstIntegrable).1,
     (realization.section15_causal_rawFiber_transfer_integrable_and_integral
      hd he reading Lambda Gamma finiteHistory query second secondIntegrable).1]
    with output firstSum secondSum
  have firstNorm : Summable (fun initial :
      {initial // realization.flowMap query initial = output} => ‖first initial.1‖) := by
    simpa only [Real.norm_eq_abs] using firstSum
  have secondNorm : Summable (fun initial :
      {initial // realization.flowMap query initial = output} => ‖second initial.1‖) := by
    simpa only [Real.norm_eq_abs] using secondSum
  exact firstNorm.of_norm.tsum_sub secondNorm.of_norm

omit hd he finiteHistory in
/-- Zero density has zero literal raw transfer at every output. -/
theorem section15_causal_rawFiber_transfer_zero_density
    (query : ℝ≥0) (output : Configuration d M.lineCount) :
    (∑' _initial : {initial // realization.flowMap query initial = output}, (0 : ℝ)) = 0 :=
  tsum_zero

omit hd he finiteHistory in
/-- The original zero-query fiber is a singleton even on exceptional
inputs, solely because the existing raw fallback is identity. -/
theorem section15_causal_rawFiber_transfer_zero_query
    (f : Configuration d M.lineCount → ℝ) (output : Configuration d M.lineCount) :
    (∑' initial : {initial // realization.flowMap 0 initial = output}, f initial.1) = f output := by
  let point : {initial // realization.flowMap 0 initial = output} :=
    ⟨output, realization.flowMap_zero output⟩
  have unique (other : {initial // realization.flowMap 0 initial = output}) : other = point := by
    apply Subtype.ext
    exact (realization.flowMap_zero other.1).symm.trans other.property
  exact (hasSum_single
    (f := fun initial : {initial // realization.flowMap 0 initial = output} => f initial.1)
    point (fun other different => (different (unique other)).elim)).tsum_eq

/-- The actual separate E and causal T raw transfers of the SAME restricted
density obey the elementary L1 triangle bound. The E map's measurability
is derived from bare E histories, not supplied as an analytic premise.
This is not the molecular (3.20) majorant. -/
theorem section15_integral_abs_extended_sub_causal_restricted_le
    (extended : ModifiedDynamicsAERealization epsilon (extendedGoverningProperty d M.lineCount epsilon))
    (extendedFinite : ∀ initial (outside : initial ∉ extended.exceptional) (query : ℝ≥0),
      (collisionTimesUpTo epsilon (extended.certificate initial outside).trajectory query).Finite)
    (query : ℝ≥0) (restricted : Set (Configuration d M.lineCount))
    (measurableRestricted : MeasurableSet restricted)
    (f : Configuration d M.lineCount → ℝ) (integrable : Integrable f) :
    (∫ output, |(∑' initial : {initial // extended.flowMap query initial = output},
        restricted.indicator f initial.1) -
      ∑' initial : {initial // realization.flowMap query initial = output},
        restricted.indicator f initial.1|) ≤
      2 * ∫ initial in restricted, |f initial| := by
  obtain ⟨extension, measurableExtension, represents⟩ :=
    exists_measurable_bareExtended_query_extension (M := M) hd he
  have extendedMeasurable : AEMeasurable (extended.flowMap query) volume := by
    apply (measurableExtension.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr
    filter_upwards [represents, measure_eq_zero_iff_ae_notMem.mp extended.exceptional_null]
      with initial represent outside
    exact (represent (extended.certificate initial outside) query
      ⟨(extended.certificate initial outside).admissible, extendedFinite initial outside query⟩).trans
      (extended.flowMapWithFallback_apply_of_not_mem (fun _ state => state) query initial outside).symm
  have restrictedIntegrable := integrable.indicator measurableRestricted
  have eLaws := extended.rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
    hd he query (fun initial outside => extendedFinite initial outside query)
    extendedMeasurable (restricted.indicator f) restrictedIntegrable
  have tLaws := realization.section15_causal_rawFiber_transfer_integrable_and_integral
    hd he reading Lambda Gamma finiteHistory query (restricted.indicator f) restrictedIntegrable
  have eBound := extended.integral_abs_rawFiber_transfer_le_of_aemeasurable_of_finiteCollisions
    hd he query (fun initial outside => extendedFinite initial outside query)
    extendedMeasurable (restricted.indicator f) restrictedIntegrable
  have tBound := realization.section15_integral_abs_causal_rawFiber_transfer_le
    hd he reading Lambda Gamma finiteHistory query (restricted.indicator f) restrictedIntegrable
  have indicatorIntegral : (∫ initial, |restricted.indicator f initial|) =
      ∫ initial in restricted, |f initial| := by
    rw [← integral_indicator measurableRestricted]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun initial => by
      by_cases member : initial ∈ restricted <;> simp [member]
  calc
    _ ≤ ∫ output,
        |∑' initial : {initial // extended.flowMap query initial = output},
          restricted.indicator f initial.1| +
        |∑' initial : {initial // realization.flowMap query initial = output},
          restricted.indicator f initial.1| :=
      integral_mono (eLaws.2.1.sub tLaws.2.1).abs (eLaws.2.1.abs.add tLaws.2.1.abs)
        (fun _ => abs_sub _ _)
    _ = (∫ output, |∑' initial : {initial // extended.flowMap query initial = output},
          restricted.indicator f initial.1|) +
        ∫ output, |∑' initial : {initial // realization.flowMap query initial = output},
          restricted.indicator f initial.1| := integral_add eLaws.2.1.abs tLaws.2.1.abs
    _ ≤ (∫ initial, |restricted.indicator f initial|) +
        ∫ initial, |restricted.indicator f initial| := add_le_add eBound tBound
    _ = _ := by rw [indicatorIntegral, ← two_mul]

end
end Boltzmann.HardSphere.ModifiedDynamicsAERealization
