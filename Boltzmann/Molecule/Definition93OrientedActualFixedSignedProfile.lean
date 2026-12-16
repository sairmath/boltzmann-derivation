module

public import Boltzmann.Molecule.Definition91ActualTwoFixedTopEvaluation
public import Boltzmann.Molecule.Definition93OrientedActualFixedSourcePair
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# The actual anchored G signed profile: integrability, bound and nonzero support

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the original-test step following the oriented cut.

The SAME original real Q is recovered from the actual free/fixed raw pair
and integrated against G's existing retained-TOP kernel at its actual
anchored tuple. The actual singleton and fixed-iff-top classification let
the existing zero/Dirac evaluation theorem prove fiber integrability and
the coefficient-one bound. No fiber-L1 or source-mass premise is supplied.

A nonzero signed profile also forces its absolute-value ENNReal profile
to be nonzero. That is the exact input needed by the separate actual
strict-contact support-witness theorem; no measurable contact choice or
new real Dirac evaluation is introduced here. Joint profile measurability
is separate and is not asserted by this theorem.

All original fixed tuples, actual C/O kinds and signed clocks are retained.
No epsilon or dimension positivity is needed. The actual fixed-output
classification already handles empty-sector allocation, so no original
no-empty premise is needed for this result (the separate pair-seed witness
retains its own no-empty hypothesis). This is not an identification of
every original mixed-fixed fiber, physical Delta or weak contact indicator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualFixedSignedProfile

open Classical MeasureTheory
open RetainedFixedTopDisintegration OrientedTwoAtomCutCarriers OrientedTwoAtomBondFixed
open GeneralCutRawStateRecovery GeneralCutOutputScheduleAlignment TerminalCutSchedule
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open scoped ENNReal

noncomputable section

/-- The actual G fiber genuinely integrates the SAME recovered original
real test, has its original coefficient-one bound, and has nonzero absolute
profile whenever its signed profile is nonzero. -/
theorem integrable_and_abs_integral_actual_fixed_output_original_test_le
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
    (schedule : data.incidence.Definition73AtomLinearization) (epsilon : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed {F} true).incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B : ℝ) (bound : ∀ state, |Q state| ≤ B) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedPath :=
      (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d
          (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
    let fixedTop : FixedTopPhase d
        (generalCutOutputData data wellFormed {F} false).incidence :=
      fun edge => parameters ⟨edge.1.1, edge.2⟩
    let source := retainedFixedTopKernel fixedSchedule fixedPath
      fixedPresentations epsilon fixedTop
    let test := fun state : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} false).incidence =>
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state))
    Integrable test source ∧
      |∫ state, test state ∂source| ≤ B ∧
      ((∫ state, test state ∂source) ≠ 0 →
        (∫⁻ state, ENNReal.ofReal |test state| ∂source) ≠ 0) := by
  let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
    (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
      (definition73RestrictStarPhase d
        (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
  let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
  let source := retainedFixedTopKernel fixedSchedule fixedPath
    fixedPresentations epsilon fixedTop
  let test := fun state : Definition73AllEdgeRealAssociatedVariables d Fixed =>
    Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state))
  change Integrable test source ∧ |∫ state, test state ∂source| ≤ B ∧
    ((∫ state, test state ∂source) ≠ 0 →
      (∫⁻ state, ENNReal.ofReal |test state| ∂source) ≠ 0)
  have one := actual_output_atomCount data wellFormed F G different exhaustive false
  have fixedIff := fixed_output_fixed_iff_top data wellFormed F G different exhaustive
    presentations 0 1 bond bondForm uniqueBond firstBond secondBond fixed_shape
  have sectionMeasurable : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d Fixed =>
        (freeState, state)) := measurable_const.prodMk measurable_id
  have testMeasurable : Measurable test :=
    hQ.comp ((measurable_recoverOriginalCutPair data wellFormed {F} d).comp
      sectionMeasurable)
  obtain ⟨integrable, estimate⟩ :=
    ActualTwoFixedTopEvaluation.integrable_and_abs_integral_le
      fixedSchedule fixedPath fixedPresentations one fixedIff epsilon fixedTop
      test testMeasurable B (fun state =>
        bound (recoverOriginalCutPair data wellFormed {F} d (freeState, state)))
  have factor : definition73AssociatedEpsilonFactor d Fixed epsilon = 1 :=
    ActualTwoFixedTopNormalization.associatedEpsilonFactor_eq_one
      fixedPath fixedPresentations fixedIff epsilon
  rw [factor, one_mul] at estimate
  refine ⟨integrable, estimate, ?_⟩
  intro nonzero zeroAbsolute
  have normBound : |∫ state, test state ∂source| ≤
      (∫⁻ state, ENNReal.ofReal |test state| ∂source).toReal := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_lintegral_norm (μ := source) test)
  rw [zeroAbsolute, ENNReal.toReal_zero] at normBound
  exact nonzero (abs_eq_zero.mp (le_antisymm normBound (abs_nonneg _)))

end

end Boltzmann.Molecule.OrientedActualFixedSignedProfile
