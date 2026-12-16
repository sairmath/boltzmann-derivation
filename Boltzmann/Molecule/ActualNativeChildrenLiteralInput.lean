module

public import Boltzmann.Molecule.ActualNativeChildrenCanonicalLimit
public import Boltzmann.Molecule.ActualOrderedLiteralIntegral

/-!
# Actual native-child joint realization and the literal original event input

The positive-scale pairing below is the literal ordered integral on the two
actual child STAR carriers with their independently defined partial laws.
It retains the SAME common profiles, the copied fixed tuple depending on
the free input, ALL signed clocks and ALL original fixed parameters.

The proved compact joint limit identifies this pairing with the existing
positive normalized original joint measure. The literal Q_M indicator is
then evaluated on that SAME measure using the proved original projection.
No discontinuous indicator is passed through a profile limit, no new Riesz
construction or local-finiteness premise is needed, and no target source
identity is supplied. The compact-limit component allows a nonfull root;
fullness is required here only for the original literal Q_M definition.
This is one cut in the joint-distribution sense, not arbitrary P8.18
iteration or an every-fixed classical child kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeChildrenLiteralInput

open Classical MeasureTheory Filter Set
open NonfullFixedCoordinateTransfer ActualNativeChildrenCanonicalLimit
open ActualMaskedBranchRemainder MaskedVectorRemainder
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualFreeConsumedClockPairing ActualFixedConsumedClockPairing
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open scoped Topology ENNReal CompactlySupported

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Free" => MoleculeData.incidence
  (generalCutOutputData data wf selection true)
local notation "Fixed" => MoleculeData.incidence
  (generalCutOutputData data wf selection false)

/-- Literal actual-child partial-operator pairing, independently on each
child's STAR carrier, not a renaming of the old vector-block pairing. -/
def nativeChildrenCanonicalPairing (d : ℕ)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ) (scale : ℝ) : ℝ :=
  let vectorProfile := (⟨1, 2, zero_lt_one, one_lt_two⟩ :
    ContDiffBump (0 : PhasePoint d)).normed volume
  let radialProfile := (⟨1, 2, zero_lt_one, one_lt_two⟩ :
    ContDiffBump (0 : ℝ)).normed volume
  let profiles := maskedResidualProfiles
    (actualConsumedMask hp presentations selection)
    (fun _ _ point => ENNReal.ofReal
      (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfile (scale • point)))
    (fun _ radius => ENNReal.ofReal (scale * radialProfile (scale * radius)))
  let original := generalCutOriginalBranchPresentationFamily hp ha selection presentations
  let free := generalCutOutputBranchPresentationFamily data wf selection true original
  let fixed := generalCutOutputBranchPresentationFamily data wf selection false original
  let freeProfiles := fun atom =>
    profiles (generalCutOutputAtomEquiv data wf selection true atom).val
  let fixedProfiles := fun atom =>
    profiles (generalCutOutputAtomEquiv data wf selection false atom).val
  let parameters := generalCutAnchoredParameters data wf selection d
  let chart := generalCutOutputRealAssociatedMeasurableEquiv data wf selection d
  definition73AssociatedEpsilonFactor d Free epsilon *
    definition73AssociatedEpsilonFactor d Fixed epsilon *
    ∫ originalFixed : Definition73FixedPhaseConfiguration d M,
      ∫ outer : Definition73RealAssociatedVariables d Free,
        (definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
          (generalCutOutputParameterizedState data wf selection d true
            (parameters originalFixed outer) outer)).toReal *
        ∫ input : Definition73RealAssociatedVariables d Fixed,
          Q (chart.symm (outer, input), originalFixed) *
            (definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
              (generalCutOutputParameterizedState data wf selection d false
                (parameters originalFixed outer) input)).toReal
          ∂(fixedNativeStarMeasure data wf selection presentations d
            (generalCutOutputFixedParameters data wf selection d false
              (parameters originalFixed outer))).prod
            (volume : Measure (Definition73RealAtomTimes Fixed))
        ∂(freeNativeStarMeasure data wf selection d).prod
          (volume : Measure (Definition73RealAtomTimes Free))

/-- The actual two-child compact distributional pairing and original
literal Q_M 1_P are evaluated by ONE proved positive joint realization.
The indicator equality is a measure-projection consumer, not a limit of
indicator-weighted profiles. Infinite lower integrals remain permitted. -/
theorem nativeChildren_realization_and_literal_indicator
    {d : ℕ} (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hfull : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling M) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d M))
    (hevent : MeasurableSet event) :
    let μ := ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) •
      nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
    let literalQ := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
    (∀ Q : C_c(Definition73RealAssociatedVariables d M ×
        Definition73FixedPhaseConfiguration d M, ℝ),
      Tendsto (nativeChildrenCanonicalPairing data wf selection d presentations epsilon Q)
        atTop (𝓝 (∫ joint, Q joint ∂μ))) ∧
    schedule.definition73FullRegularAssociatedLIntegral hfull hp presentations epsilon
        (event.indicator (fun input => ENNReal.ofReal (literalQ input))) =
      ∫⁻ joint, event.indicator (fun input => ENNReal.ofReal (literalQ input)) joint.1 ∂μ := by
  intro μ literalQ
  constructor
  · intro Q
    have result := tendsto_nativeChildren_canonical_normalized_nonfull_joint_compact
      data wf selection schedule presentations hd hepsilon Q Q.continuous Q.hasCompactSupport
    change Tendsto (nativeChildrenCanonicalPairing data wf selection d presentations epsilon Q)
      atTop (𝓝 (definition73AssociatedEpsilonFactor d M epsilon *
        ∫ joint, Q joint ∂nonfullFixedRegularJointMeasure schedule presentations epsilon))
      at result
    have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d M epsilon :=
      (zpow_pos hepsilon _).le
    simpa only [μ, integral_smul_measure, ENNReal.toReal_ofReal nonnegative, smul_eq_mul]
      using result
  · let positiveQ := fun input => ENNReal.ofReal (literalQ input)
    have measurableQ : Measurable positiveQ :=
      ENNReal.measurable_ofReal.comp
        (measurable_definition73RealTimeZeroExtension
          (measurable_definition73FullLiteralEquation78Input
            hfull lowest labels tau fA initialLinks))
    have projection := ActualOrderedLiteralIntegral.nonfullFixedRegularJointMeasure_map_fst
      (d := d) schedule hfull hp presentations epsilon
    have projected :
        (∫⁻ joint, event.indicator positiveQ joint.1
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
        ∫⁻ input, event.indicator positiveQ input
          ∂schedule.definition73FullRegularAssociatedMeasure hfull hp presentations epsilon := by
      rw [← projection]
      exact (lintegral_map (measurableQ.indicator hevent) measurable_fst).symm
    change schedule.definition73FullRegularAssociatedLIntegral hfull hp presentations epsilon
        (event.indicator positiveQ) =
      ∫⁻ joint, event.indicator positiveQ joint.1
        ∂ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) •
          nonfullFixedRegularJointMeasure schedule presentations epsilon
    rw [lintegral_smul_measure, projected]
    rfl

end
end Boltzmann.Molecule.ActualNativeChildrenLiteralInput
