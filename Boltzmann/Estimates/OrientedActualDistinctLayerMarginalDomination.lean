module

public import Boltzmann.Estimates.OrientedActualDistinctLayerOriginalLogGain
public import Boltzmann.Molecule.Definition93OrientedActualFixedBoundaryMarginal

/-!
# Different-layer domination of the original weighted ALL-fixed marginal

Locked arXiv:2408.07818v3, Definition 7.3(4),
equation (7.6), and Proposition 9.3(1), printed pages 64--65 and 78--79.

The existing original-joint weighted marginal identity is combined with
the actual different-layer logarithmic bound applied to the SAME original
|Q|. Actual G-fiber and F-outer integrability justify both real/lower
integral conversions. The literal original epsilon prefactor gives measure
domination on native volume of ALL original fixed-end variables.

Only original all-edge velocity support, the original time domain and
different ORIGINAL layer labels are required; there is no support
alternative (9.22). The explicit Ktotal threshold is fixed before varying
the real support exponent and original Q. No source law, every-fixed-fiber
equality, independent cut input, total finite mass, density-measurability,
endpoint-speed or ambient AE restriction premise is added.

Both actual C/O kinds, signed clocks and original fixed coordinates remain.
This is a bound for the independently constructed original regular joint
measure, whose compact joint distributional profile limit is established
separately. Discontinuous physical indicators inside approximation limits,
other orientations and the remaining Proposition 9.3 cases are not claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualDistinctLayerMarginalDomination

open Classical MeasureTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery OrientedActualDistinctLayerOriginalLogGain
open OrientedActualFixedBoundaryMarginal OrientedActualFixedSignedProfile
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- The SAME original |Q|-weighted joint source, pushed to the literal
ALL-fixed boundary and normalized by its original epsilon factor, is
dominated by the exact logarithmic gain times native fixed volume. -/
theorem normalized_weighted_joint_fixed_le_volume
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (differentLayers : data.layers.atomLayer F ≠ data.layers.atomLayer G)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let q : ℝ := 1 + 1 / Real.log 2
      let Kbox : ℝ := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * (tau.1 : ℝ)) +
          4 * (tau.1 : ℝ) * (16 : ℝ) ^ (d - 1) +
          (tau.1 : ℝ) * (3 + T) * (2 * (3 + T)) ^ d)
      let Ktotal : ℝ := Kbox +
        (HardSphere.collisionSphereMeasure d Set.univ).toReal * (2 : ℝ) ^ (d + 1)
      epsilon ≤ Real.exp (-(max 1 Ktotal)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
        (((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity
          (fun state => ENNReal.ofReal |Q state|)).map
            (fun state => definition73RestrictFixedPhase d data.incidence state.1)) ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)) •
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
  let Free := (generalCutOutputData data wellFormed {F} true).incidence
  let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let freeSource := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
    retainedFixedBottomKernel freeSchedule freePresentations epsilon
      (fun _ => originalFixed firstFixed)
  let fixedSource := fun (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) =>
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d Free freeState.1))
    let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
    retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop
  let H := fun (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) =>
    ∫ fixedState, |Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))|
      ∂fixedSource originalFixed freeState
  let density := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ freeState,
      ∫⁻ fixedState,
        ENNReal.ofReal |Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))|
        ∂fixedSource originalFixed freeState
      ∂freeSource originalFixed
  let originalSource := schedule.definition73ScheduledRegularJointMeasure
    (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  let boundaryVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let gainConstant := epsilon ^ upsilon *
    |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)
  have factor_nonnegative : 0 ≤ factor := by
    exact (zpow_pos he (definition73AssociatedEpsilonExponent d data.incidence)).le
  have absolute_bound : ∀ state, |(|Q state|)| ≤ 1 := by
    intro state
    simpa only [abs_abs] using bound state
  have density_bound (originalFixed : Definition73FixedPhaseConfiguration d data.incidence) :
      ENNReal.ofReal factor * density originalFixed ≤ ENNReal.ofReal gainConstant := by
    have gain := integrable_and_abs_normalizedIntegral_le_original_distinct_layers_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd2 he tau differentLayers hsmall upsilon hupsilon
      originalFixed Cstar (fun state => |Q state|) hQ.abs absolute_bound
      (fun originalState nonzero => support originalState (fun zero =>
        nonzero (by rw [zero, abs_zero])))
    change Integrable (H originalFixed) (freeSource originalFixed) ∧
      |factor * ∫ freeState, H originalFixed freeState ∂freeSource originalFixed| ≤
        gainConstant at gain
    have fiber_integrable (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
        Integrable
          (fun fixedState =>
            |Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))|)
          (fixedSource originalFixed freeState) :=
      (integrable_and_abs_integral_actual_fixed_output_original_test_le
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape schedule epsilon originalFixed freeState
        (fun state => |Q state|) hQ.abs 1 absolute_bound).1
    have profile_nonnegative (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
        0 ≤ H originalFixed freeState :=
      integral_nonneg (fun _ => abs_nonneg _)
    have inner_conversion (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
        ENNReal.ofReal (H originalFixed freeState) =
          ∫⁻ fixedState,
            ENNReal.ofReal |Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))|
            ∂fixedSource originalFixed freeState :=
      ofReal_integral_eq_lintegral_ofReal (fiber_integrable freeState)
        (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    have outer_conversion :
        ENNReal.ofReal (∫ freeState, H originalFixed freeState ∂freeSource originalFixed) =
          density originalFixed := by
      calc
        _ = ∫⁻ freeState, ENNReal.ofReal (H originalFixed freeState)
            ∂freeSource originalFixed :=
          ofReal_integral_eq_lintegral_ofReal gain.1
            (Filter.Eventually.of_forall profile_nonnegative)
        _ = density originalFixed := lintegral_congr inner_conversion
    calc
      ENNReal.ofReal factor * density originalFixed =
          ENNReal.ofReal (factor *
            ∫ freeState, H originalFixed freeState ∂freeSource originalFixed) := by
        rw [ENNReal.ofReal_mul factor_nonnegative, outer_conversion]
      _ ≤ ENNReal.ofReal gainConstant :=
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans gain.2)
  have marginal :
      (originalSource.withDensity (fun state => ENNReal.ofReal |Q state|)).map reader =
        boundaryVolume.withDensity density :=
    map_weighted_joint_fixed_eq_actual_nested_density
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule (by omega) he
      (ENNReal.measurable_ofReal.comp hQ.abs)
  change ENNReal.ofReal factor •
      ((originalSource.withDensity (fun state => ENNReal.ofReal |Q state|)).map reader) ≤
    ENNReal.ofReal gainConstant • boundaryVolume
  rw [marginal]
  calc
    ENNReal.ofReal factor • boundaryVolume.withDensity density =
        boundaryVolume.withDensity (ENNReal.ofReal factor • density) :=
      (withDensity_smul' (ENNReal.ofReal factor) density ENNReal.ofReal_ne_top).symm
    _ ≤ boundaryVolume.withDensity (fun _ => ENNReal.ofReal gainConstant) :=
      withDensity_mono (Filter.Eventually.of_forall density_bound)
    _ = ENNReal.ofReal gainConstant • boundaryVolume := withDensity_const _

end

end Boltzmann.Molecule.OrientedActualDistinctLayerMarginalDomination
