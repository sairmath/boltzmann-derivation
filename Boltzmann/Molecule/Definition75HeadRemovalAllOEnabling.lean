module

public import Boltzmann.Molecule.Definition73AllODeletionCompletedBeforeCollisionGate
public import Boltzmann.Molecule.Definition75HeadRemovalClockTransport
public import Boltzmann.Molecule.Definition75HeadRemovalRegularStateTransport
public import Boltzmann.Molecule.Definition73ODeletionTimeDomain
public import Boltzmann.Molecule.ODeletionCanonicalConsequences

/-!
# Actual all-O collision enabling after canonical head removal

Locked source: arXiv:2408.07818v3, complete Definitions 3.7--3.8,
3.10--3.11, 3.15--3.17 including Footnote 6, Definition 3.22,
Remark 3.24, Definition 7.3, Remark 7.4 and Proposition 7.5 part 3,
printed pages 27--30, 32--33 and 64--67, especially (7.14)--(7.16).

Fullness already in the removal input constructs two independently chosen
genuine all-O-deleted C targets. They are not asserted to be a unique
canonical molecule. Their actual associated reductions are constructed
from original regular data, strict D and separate injectivity. No target
regularity, clock alignment, deletion existence or certificate is assumed.

Strictly after the original head time, original precontact AND the actual
C-target completed-before gate agree with their retained counterparts.
This uses the complete physical collision germ between the two mixed
assemblies and the exact physical collision characterization on each
actual all-O target. It does not equate bare gates or replace physical
C-prescription by the raw mixed gate. The two O-deletion choices need not
commute step by step.

Dimension at least two, positive lowest layer and diameter, positive width,
original regularity, whole strict D and injective clocks remain explicit.
The original layer origin is unchanged; the head need not be earliest in
real time. Empty particle lines and an atom-free retained target remain.
This is not history-oracle acceptance, prescribed governing-flow
continuation, the physical-indicator recursion or full Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition75SmallestAtomRemovalInput

open Classical Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {source : MoleculeData} {d : ℕ}
  (input : Definition75SmallestAtomRemovalInput source)

private theorem retainedClockReader
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (input.retainedAssociatedVariablesTransport state).2 =
      input.deletion.definition73RealAtomTimesTransport state.2 := by
  funext atom
  change (input.retainedAssociatedVariablesTransport state).2 atom =
    state.2 (input.deletion.atomEquiv.symm atom).1
  rw [input.retainedAssociatedVariablesTransport_time,
    input.retainedAtomEquiv_symm_apply_val]

private theorem retainedDomain
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau) :
    (input.retainedAssociatedVariablesTransport state).2 ∈
      definition73RealAssociatedTimeDomain input.deletionTarget.layers tau := by
  rw [retainedClockReader input state]
  exact input.deletion.definition73RealAtomTimesTransport_mem_realAssociatedTimeDomain
    tau state.2 hD

private theorem retainedInjective
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hinjective : Function.Injective state.2) :
    Function.Injective (input.retainedAssociatedVariablesTransport state).2 := by
  rw [retainedClockReader input state]
  exact input.deletion.injective_definition73RealAtomTimesTransport state.2 hinjective

private theorem retainedLowest
    (hlowest : 1 ≤ source.layers.bounds.ellLo) :
    1 ≤ input.deletionTarget.layers.bounds.ellLo := by
  rw [← input.deletionTarget_bounds_eq]
  exact hlowest

variable (hd : 2 ≤ d) (hlowest : 1 ≤ source.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling source.incidence)
  (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
  (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
  (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
  (hregular : ∀ atom,
    state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
  (hD : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
  (hinjective : Function.Injective state.2)

local notation "RetainedState" => input.retainedAssociatedVariablesTransport state
local notation "RetainedLabels" => input.deletion.definition73TransportNormalizedLineLabeling labels
local notation "RetainedPresentations" =>
  input.deletionTarget_wellFormed.definition73AtomBranchPresentationFamily
local notation "RetainedRegular" =>
  input.all_mem_regularContactStateSet_retainedAssociatedVariablesTransport
    presentations epsilon state hregular RetainedPresentations

/-- The two independently constructed genuine C targets give the same
physical enabling condition strictly after the original head. The source
pair is transported through the literal head and all-O particle casts. -/
theorem allOCompletedBeforeCollisionEnabled_after_head_iff
    (query : ℝ≥0)
    (hafter : state.2 input.currentAtom <
      ((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) + (query : ℝ))
    (pair : DistinctParticlePair source.incidence.lineCount) :
    let sourceC := Classical.choice
      (allODeletedCMolecule_nonempty_full source input.wellFormed input.full)
    let retainedC := Classical.choice
      (allODeletedCMolecule_nonempty_full input.deletionTarget
        input.deletionTarget_wellFormed input.deletionTarget_isFull)
    let sourceShifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    let retainedShifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((input.deletionTarget.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm
        RetainedState
    let sourceTrajectory :=
      input.wellFormed.linePathWellFormed.definition73AssembledTrajectory
        labels sourceShifted.1 sourceShifted.2
    let retainedTrajectory :=
      input.deletionTarget_wellFormed.linePathWellFormed.definition73AssembledTrajectory
        RetainedLabels retainedShifted.1 retainedShifted.2
    let sourceReduction := sourceC.deletion.definition73AssembledAssociatedReductionOfOriginalState
      hd hlowest labels presentations tau hepsilon state hregular hD hinjective
    let retainedReduction :=
      retainedC.deletion.definition73AssembledAssociatedReductionOfOriginalState
        hd (retainedLowest input hlowest) RetainedLabels RetainedPresentations tau hepsilon
        RetainedState RetainedRegular (retainedDomain input tau state hD)
        (retainedInjective input state hinjective)
    let retainedPair := mapDistinctLabelPair (finCongr input.deletion.lineCount_eq) pair
    (ParticlePairPrecollisionalAt epsilon sourceTrajectory query pair ∧
      MoleculePrescribedGate sourceC.target
        (sourceC.deletion.transportNormalizedLineLabeling labels)
        (sourceReduction.completedBefore query)
        (mapDistinctLabelPair (finCongr sourceC.deletion.lineCount_eq) pair)) ↔
    (ParticlePairPrecollisionalAt epsilon retainedTrajectory query retainedPair ∧
      MoleculePrescribedGate retainedC.target
        (retainedC.deletion.transportNormalizedLineLabeling RetainedLabels)
        (retainedReduction.completedBefore query)
        (mapDistinctLabelPair (finCongr retainedC.deletion.lineCount_eq) retainedPair)) := by
  let sourceC := Classical.choice
    (allODeletedCMolecule_nonempty_full source input.wellFormed input.full)
  let retainedC := Classical.choice
    (allODeletedCMolecule_nonempty_full input.deletionTarget
      input.deletionTarget_wellFormed input.deletionTarget_isFull)
  have sourceCriterion :=
    sourceC.deletion.particlePairCollisionAt_definition73LocalClockAssembledTrajectory_iff_allOCompletedBeforeGate
      hd hlowest labels presentations tau hepsilon state hregular hD hinjective query pair
  have retainedCriterion :=
    retainedC.deletion.particlePairCollisionAt_definition73LocalClockAssembledTrajectory_iff_allOCompletedBeforeGate
      hd (retainedLowest input hlowest) RetainedLabels RetainedPresentations tau hepsilon
      RetainedState RetainedRegular (retainedDomain input tau state hD)
      (retainedInjective input state hinjective) query
      (mapDistinctLabelPair (finCongr input.deletion.lineCount_eq) pair)
  have collision := input.particlePairCollisionAt_retained_clockOrigin_symm_iff_after_head
    labels state hD.2 (((source.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
    query hafter epsilon pair
  have retainedCriterion' := retainedCriterion
  simp only [← input.deletionTarget_bounds_eq] at retainedCriterion'
  exact sourceCriterion.symm.trans (collision.trans retainedCriterion')

end

end Boltzmann.Molecule.Definition75SmallestAtomRemovalInput
