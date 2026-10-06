module

public import Boltzmann.Molecule.ActualMixedTwoAnchorReadback
public import Boltzmann.Molecule.ActualMixedTwoStateRecovery
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral

/-!
Actual co-singleton mixed-two native insertion. The original full source
is evaluated by the actual free source and the independently defined mixed
fixed child at its dependent Definition 8.12 parameter. No analytic source
law, coordinate alignment, or null-set restriction is an input.

The structural one-atom/carrier data below are produced from this actual
fixed output by exists_actual_mixed_two_family. This endpoint is an
elementary mixed-two O deletion cut, not arbitrary Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReviewerP814MixedTwoSourceInsertion

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutOutputNormalization
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery
open ActualDeletedComplementSource ActualODeletionZeroExpansion
open ActualOneAtomMixedOFixedEvaluation ActualOneAtomMixedOFixedSource
open ReviewerP814MixedTwoNativeInsertion ReviewerP814MixedTwoClockSource
open ReviewerP814MixedTwoFreeReadback ReviewerP814MixedTwoAnchorReadback
open ReviewerP814MixedTwoStateRecovery
open OverlapClockKernel
open scoped ENNReal

noncomputable section
attribute [local instance] Classical.propDecidable Fintype.ofFinite

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "B" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S false)

/-- SAME complete measurable Q, both actual output sources, and the actual
dependent copied fixed input. Shape/branch carriers are structural only;
all free-source support, source choice, and coordinate equalities are proved
inside the argument. -/
theorem lintegral_original_eq_native_mixed_fixed
    {d : ℕ} (full : source.IsFull)
    (shape : (B).PieceIsTwo Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (A).Definition73AtomLinearization)
    (scheduleB : (B).Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (A).Definition73AtomBranchPresentationFamily)
    (pB : (B).Definition73AtomBranchPresentationFamily)
    (one : (B).atomCount = 1)
    (bottomShape : ∀ edge : (B).Edge, (B).IsBottomEnd edge ↔
      edge = (pB (scheduleB.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (pB (scheduleB.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixedShape : ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔
      edge = (pB (scheduleB.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (pB (scheduleB.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (hO : (B).atomKind (scheduleB.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ freeState, ∫⁻ fixedState,
        Q (recoverOriginalCutPair source deletion.sourceWellFormed S d
          (freeState, fixedState))
          ∂mixedFixedKernel scheduleB
            (generalCutOutputData_wellFormed source deletion.sourceWellFormed S false).linePathWellFormed
            pB one bottomShape fixedShape epsilon
            (generalCutOutputFixedParameters source deletion.sourceWellFormed S d false
              (generalCutAnchoredParameters source deletion.sourceWellFormed S d
                (full_original_fixed source full d)
                (definition73RestrictStarPhase d (A) freeState.1, freeState.2)))
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
  classical
  let atom := scheduleB.atomAt (Fin.cast one.symm (0 : Fin 1))
  let p := pB atom
  let expanded := fun freeState : Definition73AllEdgeRealAssociatedVariables d A =>
    zeroExpansion deletion (deletedWholeStateEquiv deletion d (freeState, fun _ => 0))
  have cardinal : Fintype.card (B).Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  have onlyAtom (other : (B).Atom) : other = atom :=
    (unique other).trans (unique atom).symm
  obtain ⟨pSource, _, allStates⟩ :=
    exists_source_for_all_free_states deletion full atom p fixedShape
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
    deletion.sourceWellFormed.linePathWellFormed presentations pSource epsilon]
  rw [lintegral_original_eq_complement_time deletion shape schedule targetSchedule
    scheduleA pSource targetPresentations pA epsilon hQ]
  apply lintegral_congr_ae
  filter_upwards [scheduleA.ae_definition73ScheduledRegularJointMeasure_contact
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed S true).linePathWellFormed
    pA epsilon] with freeState regular
  obtain ⟨fixedRead, serial, pairRead⟩ := allStates pA epsilon freeState regular
  rw [lintegral_actual_anchored_mixed_kernel_eq_clock source deletion.sourceWellFormed S
    scheduleB pB one bottomShape fixedShape hO (full_original_fixed source full d)
    freeState epsilon hQ, pairRead]
  apply lintegral_congr
  intro time
  have freeRead := free_readback_of_regular deletion pA epsilon freeState regular
  change generalCutOutputState source deletion.sourceWellFormed S true
    (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S (expanded freeState)) = freeState at freeRead
  have recovery := recover_original_mixed_update source deletion.sourceWellFormed S
    (expanded freeState) atom onlyAtom p bottomShape fixedShape
    (generalCutOutputFixedParameters source deletion.sourceWellFormed S d false
      (generalCutAnchoredParameters source deletion.sourceWellFormed S d
        (full_original_fixed source full d)
        (definition73RestrictStarPhase d (A) freeState.1, freeState.2))) time
      fixedRead.symm serial
  rw [freeRead, fixed_atom_is_deleted_site deletion atom, pairRead] at recovery
  exact (congrArg Q recovery).symm

/-- The original normalized full associated functional, at the SAME test,
equals the actual free integral followed by the independent mixed fixed
kernel. Both literal epsilon factors and the dependent parameter remain.
All dimensions and all positive diameters are retained. -/
theorem fullRegularAssociatedLIntegral_native_mixed_fixed
  {d : ℕ} (full : source.IsFull)
  (shape : (B).PieceIsTwo Finset.univ Finset.univ)
  (schedule : source.incidence.Definition73AtomLinearization)
  (targetSchedule : target.incidence.Definition73AtomLinearization)
  (scheduleA : (A).Definition73AtomLinearization)
  (scheduleB : (B).Definition73AtomLinearization)
  (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
  (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
  (pA : (A).Definition73AtomBranchPresentationFamily)
  (pB : (B).Definition73AtomBranchPresentationFamily)
  (one : (B).atomCount = 1)
  (bottomShape : ∀ edge : (B).Edge, (B).IsBottomEnd edge ↔
    edge = (pB (scheduleB.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
    edge = (pB (scheduleB.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
  (fixedShape : ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔
    edge = (pB (scheduleB.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
    edge = (pB (scheduleB.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
  (hO : (B).atomKind (scheduleB.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)

    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {Q : Definition73RealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let allEdgeQ : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞ :=
      fun state => Q ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (d := d) full).symm state)
    let nativeKernel : Kernel (Definition73FixedPhaseConfiguration d B)
        (Definition73AllEdgeRealAssociatedVariables d B) :=
      mixedFixedKernel (M := B) (d := d) scheduleB
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed S false).linePathWellFormed
        pB one bottomShape fixedShape epsilon
    let freeMeasure : Measure (Definition73AllEdgeRealAssociatedVariables d A) :=
      scheduleA.definition73ScheduledRegularJointMeasure (d := d) pA epsilon
    schedule.definition73FullRegularAssociatedLIntegral (d := d) full
        deletion.sourceWellFormed.linePathWellFormed presentations epsilon Q =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (A) epsilon) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
          ∫⁻ freeState : Definition73AllEdgeRealAssociatedVariables d A,
            (∫⁻ fixedState : Definition73AllEdgeRealAssociatedVariables d B,
              allEdgeQ (recoverOriginalCutPair source deletion.sourceWellFormed S d
                (freeState, fixedState))
              ∂nativeKernel
                (generalCutOutputFixedParameters source deletion.sourceWellFormed S d false
                  (generalCutAnchoredParameters source deletion.sourceWellFormed S d
                    (full_original_fixed source full d)
                    (definition73RestrictStarPhase d (A) freeState.1, freeState.2))))
          ∂freeMeasure) := by
  intro allEdgeQ nativeKernel freeMeasure
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let test := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
    Q (chart.symm state)
  have htest : Measurable test := hQ.comp chart.symm.measurable
  have sourceRead :
      (∫⁻ state, test state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫⁻ input, Q input ∂schedule.definition73FullRegularAssociatedMeasure full
          deletion.sourceWellFormed.linePathWellFormed presentations epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      deletion.sourceWellFormed.linePathWellFormed presentations epsilon,
      lintegral_map htest chart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg Q (chart.symm_apply_apply input)
  have actual := lintegral_original_eq_native_mixed_fixed deletion full shape schedule
    targetSchedule scheduleA scheduleB presentations targetPresentations pA pB one
    bottomShape fixedShape hO epsilon htest
  have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d (A) epsilon :=
    zpow_nonneg hepsilon.le _
  have factors :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.incidence epsilon) =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (A) epsilon) *
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) := by
    rw [← generalCutOutput_associatedEpsilonFactor_mul source deletion.sourceWellFormed
      S d (ne_of_gt hepsilon), ENNReal.ofReal_mul nonnegative]
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  rw [← sourceRead, actual, factors, mul_assoc]

end
end Boltzmann.Molecule.ReviewerP814MixedTwoSourceInsertion
