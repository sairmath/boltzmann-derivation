module

public import Boltzmann.Estimates.Proposition518Equation579H0SelectedAggregateLIntegral
public import Boltzmann.Main.Proposition518Equation579EmptyPenroseFiberNormalization
public import Boltzmann.Main.Proposition518Equation579H0SelectedForestAllH0Rate
public import Boltzmann.Main.Proposition518Equation579RawAggregateCumulantRepresentation
public import Boltzmann.Molecule.Proposition325InitialDensityBridge
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# Raw aggregate cumulant rate for equation (5.79)

## Source map

Equation (3.15) on printed page 34 is the complete finite subset expansion
of the layer-zero cumulant target.  The initial-value clause of equation
(3.16) identifies its one-particle tensor with the normalized initial
density, while the zero-layer clause of equation (3.18) and the layer-zero
truncation match connect that target to the zero-time correlation.  Equation
(5.70) on printed page 54 is the corresponding canonical target.

On printed page 55, equations (5.74)--(5.79) reconstruct that target as the
complete raw Penrose aggregate.  The imported representation theorem proves
the aggregate equality almost everywhere, and the imported empty-fiber
theorem proves pointwise that the raw graph factor in its unique empty-`H0`
summand is exactly `1`.  Thus the full empty summand is
`oneParticleTensorComplement (data.fA 0) ∅ z`.  Splitting the raw finite sum
at that empty carrier therefore leaves only nonempty `H0` terms.  Each such
raw term is identified pointwise with its canonical signed ambient series and
bounded in the forward direction by the selected-forest majorant used toward
equations (5.80)--(5.82) on printed pages 55--56.

Only `Proposition325InitialApproximation`, the initial-value clause of
equation (3.16), supplies measurability of `data.fA 0` and the exact normalized
complement-tensor product integral in the representation-neutral cores.  The
finite nonempty-`H0` sum consequently passes through the extended integral and
becomes the existing sum of exact pre-absorption branch integrals.  The
all-target threshold then gives the epsilon-power layer-zero gap rate with the
same `parameters.epsilon` in every factor.  The pre-existing raw-aggregate
interfaces are retained as one-way wrappers through `h316.1`.  The final
initial-law theorem remains on the complete package because constructing its
raw aggregate representation still uses equations (3.15), (3.16), and (3.18),
the layer-zero match, and the supplied initial-law and original-flow matches.

## Scope and nonclaims

The aggregate equality is used only to rewrite the complete aggregate.  The
proof then splits and estimates the raw finite sum itself; it never projects
the aggregate equality onto an individual cumulant and assumes no
`RepresentationAt` family.  No `Proposition325EmptyCumulant` premise is
needed because the raw empty branch is normalized structurally and
pointwise.  There is no infinite sum--integral interchange.

This module proves a layer-zero cumulant-gap rate, not the genuine zero-time
`correlationErrorL1` rate: the independent excluded-overlap estimate and its
finite power absorption remain downstream in Step 5 on printed page 62.  It
does not prove a termwise form of full equation (5.79), equations (5.81) or
(5.82), Proposition 5.18, the missing `B0` estimate, a positive-time estimate,
or Theorem 1.

The neutral cores do not reconstruct `Proposition325Equation316`, assert an
equivalence with it, or provide the raw aggregate representation.  The legacy
wrappers project only the initial approximation in the forward direction.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private def rawAggregateRateEmptyPaperLabelSubset
    (s : ℕ) : PaperLabelSubset s :=
  ⟨∅, by simp [paperParticleLabelSet]⟩

@[simp] private theorem rawAggregateRateEmptyPaperLabelSubset_val (s : ℕ) :
    (rawAggregateRateEmptyPaperLabelSubset s).1 = ∅ := rfl

private theorem rawAggregateRatePaperLabelSubset_ne_empty_iff_nonempty
    {s : ℕ} (H0 : PaperLabelSubset s) :
    H0 ≠ rawAggregateRateEmptyPaperLabelSubset s ↔ H0.1.Nonempty := by
  constructor
  · intro hne
    rw [Finset.nonempty_iff_ne_empty]
    intro hval
    apply hne
    apply Subtype.ext
    simpa using hval
  · intro hnonempty hEq
    apply (Finset.nonempty_iff_ne_empty.mp hnonempty)
    simpa using congrArg Subtype.val hEq

private theorem
    rawAggregateRateErase_emptyPaperLabelSubset_eq_filter_nonempty
    (s : ℕ) :
    (Finset.univ : Finset (PaperLabelSubset s)).erase
        (rawAggregateRateEmptyPaperLabelSubset s) =
      Finset.univ.filter (fun H0 : PaperLabelSubset s ↦ H0.1.Nonempty) := by
  ext H0
  simp only [Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_filter, true_and,
    rawAggregateRatePaperLabelSubset_ne_empty_iff_nonempty]

private theorem
    abs_layerZeroCumulantExpansion_sub_tensor_ae_le_selectedMajorant_of_rawAggregate
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hrepresentation :
      Proposition518Equation579RawAggregateCumulantRepresentation data)
    (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
    ∀ᵐ z : PaperConfiguration d s ∂volume,
      |proposition325LayerZeroCumulantExpansion data s z -
          oneParticleTensorComplement (data.fA 0) ∅ z| ≤
        proposition518LayerZeroNonemptyCumulantMajorant data
          (fun H0 z ↦
            equation579H0RestrictedSelectedMajorant
              data H0 H0 (fun _ h ↦ h) z) z := by
  classical
  have haggregate :=
    (measurePreserving_paperConfigurationToConfiguration d s)
      |>.quasiMeasurePreserving.ae_eq_comp
        (hrepresentation s hs1 hsA)
  filter_upwards [haggregate] with z haggregatez
  have hinverse :
      (paperConfigurationMeasurableEquiv d s).symm
          (paperConfigurationToConfiguration z) = z := by
    change (paperConfigurationMeasurableEquiv d s).symm
        ((paperConfigurationMeasurableEquiv d s) z) = z
    exact MeasurableEquiv.symm_apply_apply _ _
  simp only [Function.comp_apply, hinverse] at haggregatez
  let empty : PaperLabelSubset s :=
    rawAggregateRateEmptyPaperLabelSubset s
  let term : PaperLabelSubset s → ℝ := fun H0 ↦
    oneParticleTensorComplement (data.fA 0) H0.1 z *
      equation579H0FilteredPenroseFiberGraphSum data H0 z
  have hemptyTerm : term empty =
      oneParticleTensorComplement (data.fA 0) ∅ z := by
    unfold term empty
    change oneParticleTensorComplement (data.fA 0) ∅ z *
        equation579H0FilteredPenroseFiberGraphSum data
          (rawAggregateRateEmptyPaperLabelSubset s) z = _
    rw [equation579H0FilteredPenroseFiberGraphSum_eq_one_of_empty
      data (rawAggregateRateEmptyPaperLabelSubset s)
        (rawAggregateRateEmptyPaperLabelSubset_val s) z, mul_one]
  have hsplit :
      equation579LayerZeroRawPenroseAggregate data z -
          oneParticleTensorComplement (data.fA 0) ∅ z =
        ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).erase empty,
          term H0 := by
    have hsum : (∑ H0 : PaperLabelSubset s, term H0) =
        (∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).erase empty,
          term H0) + term empty := by
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
    unfold equation579LayerZeroRawPenroseAggregate
    change (∑ H0 : PaperLabelSubset s, term H0) - _ = _
    rw [hsum, hemptyTerm]
    ring
  rw [← haggregatez, hsplit]
  unfold proposition518LayerZeroNonemptyCumulantMajorant
  rw [← rawAggregateRateErase_emptyPaperLabelSubset_eq_filter_nonempty s]
  calc
    |∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).erase empty,
        term H0| ≤
        ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).erase empty,
          |term H0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ H0 ∈
        (Finset.univ : Finset (PaperLabelSubset s)).erase empty,
          |oneParticleTensorComplement (data.fA 0) H0.1 z| *
            equation579H0RestrictedSelectedMajorant
              data H0 H0 (fun _ h ↦ h) z := by
      apply Finset.sum_le_sum
      intro H0 _hH0
      unfold term
      rw [abs_mul,
        equation579H0FilteredPenroseFiberGraphSum_eq_ambientSeriesSum]
      exact mul_le_mul_of_nonneg_left
        (abs_equation579H0FilteredAmbientSeriesSum_le_selectedMajorant
          data H0 H0 (fun _ h ↦ h) z)
        (abs_nonneg _)
    _ = _ := rfl

private theorem measurable_fA_zero_for_rawAggregateRate
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data) :
    Measurable (data.fA 0) := by
  have heq : data.fA 0 = fun w ↦
      (data.initialOneParticleDensity w).toReal := by
    funext w
    exact
      (initialOneParticleDensity_toReal_eq_fA_zero_of_initialApproximation
        hinitial w).symm
  rw [heq]
  exact data.initialOneParticleDensity.measurable_toFun.ennreal_toReal

private theorem measurable_selectedLayerTargetTerm_for_rawAggregateRate
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (H0 : PaperLabelSubset s) :
    Measurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        (|oneParticleTensorComplement (data.fA 0) H0.1 z| *
          equation579H0RestrictedSelectedMajorant
            data H0 H0 (fun _ h ↦ h) z)) := by
  exact (((measurable_oneParticleTensorComplement
      (measurable_fA_zero_for_rawAggregateRate hinitial) H0.1).abs).mul
    (measurable_equation579H0RestrictedSelectedMajorant_self
      data H0)).ennreal_ofReal

private theorem
    lintegral_layerZeroNonemptyH0RestrictedSelectedMajorant_eq_sum_preAbsorptionIntegralSum_for_rawAggregateRate
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data) :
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
      lintegral_fAZeroComplementTensor_mul_h0RestrictedSelectedMajorant_eq_preAbsorptionIntegralSum_of_initialApproximation
        hinitial H0
  · intro H0 _
    exact
      (measurable_selectedLayerTargetTerm_for_rawAggregateRate
        hinitial H0).aemeasurable

/-- From the initial approximation, a complete raw aggregate representation
controls the actual layer-zero cumulant gap by the exact finite sum of
nonempty selected-forest pre-absorption integrals.  No termwise cumulant
representation is assumed. -/
theorem
    layerZeroCumulantExpansionGapL1_le_sum_preAbsorptionIntegralSum_of_rawAggregate_of_initialApproximation
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (hrepresentation :
      Proposition518Equation579RawAggregateCumulantRepresentation data)
    (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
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
                data H0 H0 (fun _ h ↦ h) z) z) ∂volume := by
      unfold paperConfigurationL1Norm
      apply lintegral_mono_ae
      filter_upwards [
        abs_layerZeroCumulantExpansion_sub_tensor_ae_le_selectedMajorant_of_rawAggregate
          hrepresentation hs1 hsA] with z hz
      exact ENNReal.ofReal_le_ofReal hz
    _ = _ :=
      lintegral_layerZeroNonemptyH0RestrictedSelectedMajorant_eq_sum_preAbsorptionIntegralSum_for_rawAggregateRate
        hinitial

/-- Compatibility form of the raw aggregate gap bound.  It uses only the
initial-value projection of the supplied equation-(3.16) package. -/
theorem
    layerZeroCumulantExpansionGapL1_le_sum_preAbsorptionIntegralSum_of_rawAggregate
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (hrepresentation :
      Proposition518Equation579RawAggregateCumulantRepresentation data)
    (hs1 : 1 ≤ s) (hsA : s ≤ parameters.A 0) :
    paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        proposition325LayerZeroCumulantExpansion data s z -
          oneParticleTensorComplement (data.fA 0) ∅ z) ≤
      ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
          (fun H0 ↦ H0.1.Nonempty),
        equation579H0SelectedPreAbsorptionIntegralSum data H0 := by
  exact
    layerZeroCumulantExpansionGapL1_le_sum_preAbsorptionIntegralSum_of_rawAggregate_of_initialApproximation
      h316.1 hrepresentation hs1 hsA

/-- The fixed-scale all-target selected-forest threshold transfers from an
initial approximation and an aggregate-only raw representation to the actual
layer-zero cumulant gap. -/
theorem
    exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_of_rawAggregate_of_initialApproximation_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤)
    (targetRate : ℝ)
    (htargetUpsilon : targetRate < initialLinkUpsilon d)
    (htargetDimension : targetRate < (d : ℝ)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters),
          Proposition325InitialApproximation data →
          Proposition518Equation579RawAggregateCumulantRepresentation data →
          ∀ {s : ℕ}, 1 ≤ s →
            (s : ℝ) ≤ |Real.log parameters.epsilon| →
            AESpatialDensityBound
                (fun w ↦ data.initialOneParticleDensity w) rho →
            paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
                proposition325LayerZeroCumulantExpansion data s z -
                  oneParticleTensorComplement (data.fA 0) ∅ z) ≤
              ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilon0, hepsilon0, hrate⟩ :=
    exists_pos_sum_nonemptyH0_equation579H0SelectedPreAbsorptionIntegralSum_le_epsilonPower_fixedScales
      d L rho hd hrho_top targetRate htargetUpsilon htargetDimension
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data hinitial
    hrepresentation s hs1 hslog hrho
  have hsA : s ≤ parameters.A 0 :=
    ((parameters.A_terminal_spec s).2 hslog).trans
      (A_terminal_le_A_zero parameters hdimension (by omega))
  exact
    (layerZeroCumulantExpansionGapL1_le_sum_preAbsorptionIntegralSum_of_rawAggregate_of_initialApproximation
      hinitial hrepresentation hs1 hsA).trans
      (hrate parameters hdimension hL hepsilon data hslog hrho)

/-- Compatibility form of the aggregate-only fixed-scale rate.  It projects
only the initial approximation from the supplied equation-(3.16) package. -/
theorem
    exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_of_rawAggregate_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤)
    (targetRate : ℝ)
    (htargetUpsilon : targetRate < initialLinkUpsilon d)
    (htargetDimension : targetRate < (d : ℝ)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters)
          (classes : Proposition325ClassEnumerations parameters)
          (integrals : Proposition325IntegralRealizations d parameters data.fA
            classes),
          Proposition325Equation316 data classes integrals →
          Proposition518Equation579RawAggregateCumulantRepresentation data →
          ∀ {s : ℕ}, 1 ≤ s →
            (s : ℝ) ≤ |Real.log parameters.epsilon| →
            AESpatialDensityBound
                (fun w ↦ data.initialOneParticleDensity w) rho →
            paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
                proposition325LayerZeroCumulantExpansion data s z -
                  oneParticleTensorComplement (data.fA 0) ∅ z) ≤
              ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilon0, hepsilon0, hrate⟩ :=
    exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_of_rawAggregate_of_initialApproximation_fixedScales
      d L rho hd hrho_top targetRate htargetUpsilon htargetDimension
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals h316
    hrepresentation s hs1 hslog hrho
  exact hrate parameters hdimension hL hepsilon data h316.1 hrepresentation
    hs1 hslog hrho

/-- The constructed aggregate initial-series representation discharges the
raw aggregate premise in the preceding layer-zero rate. -/
theorem
    exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_of_initialLaw_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤)
    (targetRate : ℝ)
    (htargetUpsilon : targetRate < initialLinkUpsilon d)
    (htargetDimension : targetRate < (d : ℝ)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (data : Proposition325Dependencies d parameters)
          (classes : Proposition325ClassEnumerations parameters)
          (integrals : Proposition325IntegralRealizations d parameters data.fA
            classes)
          (initial : Proposition325InitialLaw d parameters)
          (originalFlow : Proposition325OriginalFlowRealization d),
          Proposition325Equation315 data →
          Proposition325Equation316 data classes integrals →
          Proposition325Equation318 data classes integrals →
          Proposition325LayerZeroTruncationMatch data →
          data.MatchesOriginalFlow initial originalFlow →
          data.MatchesInitialLaw initial →
          ∀ {s : ℕ}, 1 ≤ s →
            (s : ℝ) ≤ |Real.log parameters.epsilon| →
            AESpatialDensityBound
                (fun w ↦ data.initialOneParticleDensity w) rho →
            paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
                proposition325LayerZeroCumulantExpansion data s z -
                  oneParticleTensorComplement (data.fA 0) ∅ z) ≤
              ENNReal.ofReal (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilon0, hepsilon0, hrate⟩ :=
    exists_pos_layerZeroCumulantExpansionGapL1_le_epsilonPower_of_rawAggregate_fixedScales
      d L rho hd hrho_top targetRate htargetUpsilon htargetDimension
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon data classes integrals initial
    originalFlow h315 h316 h318 hzero hflow hinitial s hs1 hslog hrho
  exact hrate parameters hdimension hL hepsilon data classes integrals h316
    (proposition518Equation579RawAggregateCumulantRepresentation_of_initialLaw
      h315 h316 h318 hzero hflow hinitial)
    hs1 hslog hrho

end

end Boltzmann.Main
