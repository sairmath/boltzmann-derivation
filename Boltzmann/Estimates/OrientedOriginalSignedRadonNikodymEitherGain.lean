module

public import Boltzmann.Molecule.Definition93OrientedOriginalBoundaryRadonNikodym
public import Boltzmann.Molecule.IteratedSignedLowerDecomposition
public import Boltzmann.Estimates.OrientedActualOriginalBoundedEitherCaseLogGain
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Signed original-boundary density under either paper hypothesis

Locked arXiv:2408.07818v3,
Definition 7.3(4), Proposition 8.14 and Proposition 9.3(1), printed
pages 64--65, 71--74 and 78--79.

The signed boundary function is defined from TWO weighted marginals of
the independently constructed ORIGINAL scheduled joint source. Their
weights are ofReal Q and ofReal (-Q), and their Radon–Nikodym derivatives
are taken against native volume on ALL original fixed parameters. The
original epsilon prefactor is retained outside their real difference.

The nonnegative original marginal identity identifies these densities AE
with the actual dependent F/G lower integrals. Genuine inner integrability
and both outer positive/negative profile integrabilities are derived from
the existing actual-kernel estimates before any lower-to-real subtraction.
This yields the SAME signed original Q, not a positive part taken after
the G integration, and transfers the original logarithmic gain to the
output essential supremum under either DIFFERENT original layers or literal
(9.22). The larger common threshold precedes upsilon, original fixed phases,
Q, B and real Cstar. Mandatory (9.22) is removed without changing the source.
No new source, L1 or density premise is assumed.

The AE carrier is native ALL-fixed volume, not an ambient test measure
restricted to a singular collision source. This is not an every-boundary
fiber limit, unrestricted physical Delta or complete Proposition 9.3 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedOriginalSignedRadonNikodymEitherGain

open Classical MeasureTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery OrientedActualFixedSignedProfile
open OrientedActualOriginalBoundedEitherCaseLogGain OrientedOriginalBoundaryRadonNikodym
open IteratedSignedLowerDecomposition
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- The independently defined signed original RN boundary function is
measurable, agrees AE with the SAME actual signed nested test, and has the
original normalized logarithmic output bound under either paper hypothesis. -/
theorem measurable_ae_eq_and_eLpNorm_top_signed_original_rnDeriv_le_either_case_log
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
    (hQ : Measurable Q) (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (paperCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      ∀ originalState, Q originalState ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|)) :
    let originalSource := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d data.incidence) := volume
    let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1
    let positiveMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
    let negativeMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let RQ := fun originalFixed => factor *
      ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
        (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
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
    let firstFixed : Definition73FixedEdge data.incidence :=
      ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
    let H := fun (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (freeState : Definition73AllEdgeRealAssociatedVariables d Free) =>
      let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
        (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
          (definition73RestrictStarPhase d Free freeState.1))
      let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
      ∫ fixedState,
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
        ∂retainedFixedTopKernel fixedSchedule
          (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
          fixedPresentations epsilon fixedTop
    let J := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
      factor * ∫ freeState, H originalFixed freeState
        ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
          (fun _ => originalFixed firstFixed)
    Measurable RQ ∧ RQ =ᵐ[boundaryVolume] J ∧
      eLpNorm RQ ∞ boundaryVolume ≤
        ENNReal.ofReal (B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)) := by
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let originalSource := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let boundaryVolume : Measure Boundary := volume
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let positiveMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
  let negativeMarginal := (originalSource.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let RQ := fun originalFixed : Boundary => factor *
    ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
      (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal)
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
  let freeSource := fun originalFixed : Boundary =>
    retainedFixedBottomKernel freeSchedule freePresentations epsilon
      (fun _ => originalFixed firstFixed)
  let fixedSource := fun (originalFixed : Boundary)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) =>
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d Free freeState.1))
    let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
    retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop
  let profile := fun (test : Original → ℝ) (originalFixed : Boundary)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) =>
    ∫ fixedState,
      test (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
      ∂fixedSource originalFixed freeState
  let density := fun (test : Original → ℝ≥0∞) (originalFixed : Boundary) =>
    ∫⁻ freeState, ∫⁻ fixedState,
      test (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
      ∂fixedSource originalFixed freeState ∂freeSource originalFixed
  let J := fun originalFixed : Boundary =>
    factor * ∫ freeState, profile Q originalFixed freeState ∂freeSource originalFixed
  let gainConstant := B * epsilon ^ upsilon *
    |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2)
  change Measurable RQ ∧ RQ =ᵐ[boundaryVolume] J ∧
    eLpNorm RQ ∞ boundaryVolume ≤ ENNReal.ofReal gainConstant
  have gainFor (test : Original → ℝ) (hTest : Measurable test)
      (testBound : ∀ state, |test state| ≤ B)
      (supportInclusion : ∀ state, test state ≠ 0 → Q state ≠ 0)
      (originalFixed : Boundary) :
      Integrable (profile test originalFixed) (freeSource originalFixed) ∧
        |factor * ∫ freeState, profile test originalFixed freeState
          ∂freeSource originalFixed| ≤ gainConstant := by
    exact integrable_and_abs_normalizedIntegral_le_original_bounded_either_case_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd2 he tau hsmall upsilon hupsilon
      originalFixed Cstar test hTest B hB testBound
      (fun state nonzero => support state (supportInclusion state nonzero))
      (by
        rcases paperCases with differentLayers | separated
        · exact Or.inl differentLayers
        · exact Or.inr (fun state nonzero =>
            separated state (supportInclusion state nonzero)))
  let positiveTest := fun state : Original => max (Q state) 0
  let negativeTest := fun state : Original => max (-Q state) 0
  have positiveBound (state : Original) : |positiveTest state| ≤ B := by
    change |max (Q state) 0| ≤ B
    rw [abs_of_nonneg (le_max_right (Q state) 0)]
    exact max_le ((le_abs_self _).trans (bound state)) hB
  have negativeBound (state : Original) : |negativeTest state| ≤ B := by
    change |max (-Q state) 0| ≤ B
    rw [abs_of_nonneg (le_max_right (-Q state) 0)]
    exact max_le ((neg_le_abs _).trans (bound state)) hB
  have positiveSupport (state : Original) (nonzero : positiveTest state ≠ 0) : Q state ≠ 0 := by
    intro zero
    apply nonzero
    simp only [positiveTest, zero, max_self]
  have negativeSupport (state : Original) (nonzero : negativeTest state ≠ 0) : Q state ≠ 0 := by
    intro zero
    apply nonzero
    simp only [negativeTest, zero, neg_zero, max_self]
  have innerIntegrable (originalFixed : Boundary)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
      Integrable (fun fixedState =>
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState)))
        (fixedSource originalFixed freeState) :=
    (integrable_and_abs_integral_actual_fixed_output_original_test_le
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape schedule epsilon originalFixed freeState Q hQ B bound).1
  have signedDecomposition (originalFixed : Boundary) :
      (∫ freeState, profile Q originalFixed freeState ∂freeSource originalFixed) =
        (density (fun state => ENNReal.ofReal (Q state)) originalFixed).toReal -
        (density (fun state => ENNReal.ofReal (-Q state)) originalFixed).toReal := by
    have positiveIntegrable := (gainFor positiveTest (hQ.max measurable_const)
      positiveBound positiveSupport originalFixed).1
    have negativeIntegrable := (gainFor negativeTest (hQ.neg.max measurable_const)
      negativeBound negativeSupport originalFixed).1
    exact (integrable_and_integral_integral_eq_toReal_pos_sub_neg
      (freeSource originalFixed) (fixedSource originalFixed)
      (fun freeState fixedState =>
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState)))
      (innerIntegrable originalFixed) positiveIntegrable negativeIntegrable).2
  have positiveIdentification :=
    (measurable_and_rnDeriv_weighted_joint_fixed_eq_actual_nested_density
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule (by omega : 0 < d) he
      (ENNReal.measurable_ofReal.comp hQ)).2
  have negativeIdentification :=
    (measurable_and_rnDeriv_weighted_joint_fixed_eq_actual_nested_density
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule (by omega : 0 < d) he
      (ENNReal.measurable_ofReal.comp hQ.neg)).2
  change positiveMarginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume]
    density (fun state => ENNReal.ofReal (Q state)) at positiveIdentification
  change negativeMarginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume]
    density (fun state => ENNReal.ofReal (-Q state)) at negativeIdentification
  have measurableRQ : Measurable RQ :=
    measurable_const.mul
      ((ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv positiveMarginal boundaryVolume)).sub
        (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv negativeMarginal boundaryVolume)))
  have actualEquality : RQ =ᵐ[boundaryVolume] J := by
    filter_upwards [positiveIdentification, negativeIdentification] with originalFixed hpos hneg
    change factor *
      ((positiveMarginal.rnDeriv boundaryVolume originalFixed).toReal -
        (negativeMarginal.rnDeriv boundaryVolume originalFixed).toReal) =
      factor * ∫ freeState, profile Q originalFixed freeState ∂freeSource originalFixed
    rw [hpos, hneg, signedDecomposition originalFixed]
  refine ⟨measurableRQ, actualEquality, ?_⟩
  rw [eLpNorm_exponent_top measurableRQ.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [actualEquality] with originalFixed equality
  rw [equality]
  have estimate := (gainFor Q hQ bound (fun _ nonzero => nonzero) originalFixed).2
  simpa only [J, Real.norm_eq_abs] using estimate

end

end Boltzmann.Molecule.OrientedOriginalSignedRadonNikodymEitherGain
