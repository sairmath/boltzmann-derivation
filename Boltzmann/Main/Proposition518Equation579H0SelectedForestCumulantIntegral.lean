module

public import Boltzmann.Estimates.Proposition518Equation579H0SelectedAggregateLIntegral
public import Boltzmann.Main.Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationBridge

/-!
# Actual cumulant integration through the selected-forest majorant

## Source map and scope

Equation (3.15), printed on page 34, is the finite outer sum over target
subsets.  Equation (3.16) on the same page identifies `data.fA 0` with the
initial one-particle density and supplies its unit absolute mass under the
explicit `Proposition325Equation316` premise.  The empty-target convention
removes only the empty term from the layer-zero gap.

Equations (5.79)--(5.80), printed on page 55, motivate the canonical retained
series and its corrected selected-close majorant.  Lean explicitly chooses
the independent tensor carrier `H = H0`; this is an implementation
specialization, not a paper identification.  The ambient series, selected
majorant, and branch-integral sum use one identical `parameters.epsilon` and
retain the exact `H1`, certified-output, and `h0Candidate F = H0` carriers.

The first theorem consumes the supplied nonempty one-target
`RepresentationAt` only in its forward almost-everywhere direction and
combines it with the imported fixed-`H0` integral bound.  The second theorem
uses the public selected-majorant measurability seam to pass the finite sum
over nonempty targets through `lintegral_finsetSum'`; no measurability premise
is left to the caller.  The imported page-62 full/local product split and
equation-(3.16) normalization identify every resulting target integral with
its exact finite pre-absorption branch sum.  This is a corrected integration
step toward equations (5.81)--(5.82), printed on page 56.

The final theorem projects the supplied globally quantified concrete-signed
representation to every nonempty target in one sector.  That global premise
remains strictly stronger: it also contains every admissible sector and the
empty target.  The upper-sector hypothesis remains explicit, while the lower
sector bound is derived target by target from nonemptiness.

## Nonclaims

No declaration constructs a cumulant representation or infers a termwise
identity from equation (3.15), an aggregate bound, or an integral.  There is
no infinite sum--integral interchange, integrability or finiteness result,
outer-target scalar compression, spatial-density or coverage construction,
epsilon threshold, or decay rate.  Equation (3.18), the zero-time correlation
bridge, the excluded-overlap term, printed equation (5.81), complete equation
(5.82), full equation (5.79), Proposition 5.18, the missing `B0` estimate, and
Theorem 1 remain downstream.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem measurable_fA_zero_for_selectedCumulantIntegral
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals) :
    Measurable (data.fA 0) := by
  have heq : data.fA 0 = fun w ↦
      (data.initialOneParticleDensity w).toReal := by
    funext w
    exact (initialOneParticleDensity_toReal_eq_fA_zero h316 w).symm
  rw [heq]
  exact data.initialOneParticleDensity.measurable_toFun.ennreal_toReal

/-- At one represented nonempty target, the normalized complement tensor
times the actual restricted cumulant has integral bounded by the exact finite
pre-absorption branch sum. -/
theorem
    lintegral_fAZeroComplementTensor_mul_abs_cumulant_le_preAbsorptionIntegralSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H0 : PaperLabelSubset s)
    (hrepresentation :
      Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
        data H0) :
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |oneParticleTensorComplement (data.fA 0) H0.1 z *
            data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)| ∂volume) ≤
      equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  calc
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |oneParticleTensorComplement (data.fA 0) H0.1 z *
            data.cumulant H0.1 0 (restrictPaperConfiguration H0 z)| ∂volume) =
      ∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |oneParticleTensorComplement (data.fA 0) H0.1 z *
            equation579H0FilteredAmbientSeriesSum data H0 H0 z| ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [hrepresentation.2] with z hz
      rw [hz]
    _ ≤ equation579H0SelectedPreAbsorptionIntegralSum data H0 :=
      lintegral_fAZeroComplementTensor_mul_abs_h0FilteredAmbientSeriesSum_le_preAbsorptionIntegralSum
        h316 H0

private theorem measurable_selectedLayerTargetTerm
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H0 : PaperLabelSubset s) :
    Measurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        (|oneParticleTensorComplement (data.fA 0) H0.1 z| *
          equation579H0RestrictedSelectedMajorant
            data H0 H0 (fun _ h ↦ h) z)) := by
  exact (((measurable_oneParticleTensorComplement
      (measurable_fA_zero_for_selectedCumulantIntegral h316) H0.1).abs).mul
    (measurable_equation579H0RestrictedSelectedMajorant_self
      data H0)).ennreal_ofReal

private theorem
    lintegral_layerZeroNonemptyH0RestrictedSelectedMajorant_eq_sum_preAbsorptionIntegralSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals) :
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          (proposition518LayerZeroNonemptyCumulantMajorant data
            (fun H0 z ↦
              equation579H0RestrictedSelectedMajorant
                data H0 H0 (fun _ h ↦ h) z) z) ∂volume) =
      ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
          (fun H0 ↦ H0.1.Nonempty),
        equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  classical
  have hfun : (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        (proposition518LayerZeroNonemptyCumulantMajorant data
          (fun H0 z ↦
            equation579H0RestrictedSelectedMajorant
              data H0 H0 (fun _ h ↦ h) z) z)) =
      fun z ↦
        ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
            (fun H0 ↦ H0.1.Nonempty),
          ENNReal.ofReal
            (|oneParticleTensorComplement (data.fA 0) H0.1 z| *
              equation579H0RestrictedSelectedMajorant
                data H0 H0 (fun _ h ↦ h) z) := by
    funext z
    unfold proposition518LayerZeroNonemptyCumulantMajorant
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro H0 _
    exact mul_nonneg (abs_nonneg _)
      (equation579H0RestrictedSelectedMajorant_nonnegative
        data H0 H0 (fun _ h ↦ h) z)
  rw [hfun, MeasureTheory.lintegral_finsetSum']
  · apply Finset.sum_congr rfl
    intro H0 _
    simpa [abs_mul, abs_of_nonneg
      (equation579H0RestrictedSelectedMajorant_nonnegative
        data H0 H0 (fun _ h ↦ h) _)] using
      lintegral_fAZeroComplementTensor_mul_h0RestrictedSelectedMajorant_eq_preAbsorptionIntegralSum
        h316 H0
  · intro H0 _
    exact (measurable_selectedLayerTargetTerm h316 H0).aemeasurable

/-- Supplied nonempty-target representations control the actual layer-zero
cumulant gap by the exact finite sum of selected-forest pre-absorption
integrals. -/
theorem layerZeroCumulantExpansionGapL1_le_sum_preAbsorptionIntegralSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (hEmpty : Proposition325EmptyCumulant data)
    (h316 : Proposition325Equation316 data classes integrals)
    (hrepresentation : ∀ H0 : PaperLabelSubset s, H0.1.Nonempty →
      Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
        data H0) :
    paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        proposition325LayerZeroCumulantExpansion data s z -
          oneParticleTensorComplement (data.fA 0) ∅ z) ≤
      ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
          (fun H0 ↦ H0.1.Nonempty),
        equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  calc
    paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        proposition325LayerZeroCumulantExpansion data s z -
          oneParticleTensorComplement (data.fA 0) ∅ z) ≤
      ∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          (proposition518LayerZeroNonemptyCumulantMajorant data
            (fun H0 z ↦
              equation579H0RestrictedSelectedMajorant
                data H0 H0 (fun _ h ↦ h) z) z) ∂volume :=
      layerZeroCumulantExpansionGapL1_le_majorantIntegral hEmpty _
        (fun H0 hH0 ↦ by
          filter_upwards [(hrepresentation H0 hH0).2] with z hz
          rw [hz]
          exact abs_equation579H0FilteredAmbientSeriesSum_le_selectedMajorant
            data H0 H0 (fun _ h ↦ h) z)
    _ = _ :=
      lintegral_layerZeroNonemptyH0RestrictedSelectedMajorant_eq_sum_preAbsorptionIntegralSum
        h316

/-- The globally quantified concrete-signed representation supplies the
nonempty fixed-sector representation family required by the preceding layer
bound. -/
theorem
    layerZeroCumulantExpansionGapL1_le_sum_preAbsorptionIntegralSum_of_concreteSigned
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (hEmpty : Proposition325EmptyCumulant data)
    (h316 : Proposition325Equation316 data classes integrals)
    (hrepresentation :
      Proposition518Equation579ConcreteSignedCumulantRepresentation data
        (fun _s H0 H1 _F z ↦
          equation579AmbientSeriesRealCoefficient data H0 H1 z))
    (hsA : s ≤ parameters.A 0) :
    paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        proposition325LayerZeroCumulantExpansion data s z -
          oneParticleTensorComplement (data.fA 0) ∅ z) ≤
      ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
          (fun H0 ↦ H0.1.Nonempty),
        equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  exact layerZeroCumulantExpansionGapL1_le_sum_preAbsorptionIntegralSum
    hEmpty h316
      (all_nonempty_H0TensorAmbientSeriesCumulantRepresentations_of_concreteSigned
        hrepresentation hsA)

end

end Boltzmann.Main
