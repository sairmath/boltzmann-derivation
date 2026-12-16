module

public import Boltzmann.Molecule.CompletedCandidateMixedTimeDomain
public import Boltzmann.Molecule.Definition317CandidateSourceParticles
public import Boltzmann.Molecule.LayerCutAssociatedHistory
public import Boltzmann.Molecule.ComponentRestrictionAssociatedHistory

/-!
# Actual regular source-particle coordinates of an arbitrary candidate

Normalize the SAME candidate's grid geometry using its derived line count,
take its actual all-line temporal cut, and pull the state through the
canonical restriction to the original layer particles. Boundary phases
come from the actual cut history, including every retained empty line.

Candidate C-kind gives regular contacts and injective clocks. Original
whole strict D gives the candidate's own strict D, also for mixed C/O
whole geometry; the existing cut and component laws restrict it. Every
target atom reads its own decoded original candidate event time.

No target state, regularity, time domain or history equality is supplied.
The physical-history and full local relative-witness consumers follow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
  {labels : NormalizedLineLabeling ambient.incidence}
  {gamma : RawTrajectory d ambient.incidence.lineCount}
  (admissible : AdmissibleTrajectory epsilon gamma)
  {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
    (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
  {completed : AtomSubmolecule ambient}
  (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
  (layer : AtomLayer candidate.data.layers.bounds)
  (originalLayer : AtomLayer ambient.layers.bounds)

local notation "Full" => candidate.data.allLineLayerCompletion
local notation "FullWF" => candidate.data.allLineLayerCompletion_wellFormed
  candidate.reduction.moleculeWellFormed
local notation "Cut" => MoleculeData.layerCutMoleculeData Full FullWF layer
local notation "CutWF" => MoleculeData.layerCutMoleculeData_wellFormed Full FullWF layer
local notation "Components" => MoleculeData.atomFreeSpectatorRestrictionComponents Cut CutWF
  (relative.candidateLayerOriginalParticles layer originalLayer)
local notation "Reduction" => relative.lineRealization.normalizedFreeTailAssociatedAtGrid admissible
local notation "State" => (AssociatedTopologicalReduction.absoluteClockEdgePhase (data := candidate.data) Reduction,
  AssociatedTopologicalReduction.absoluteClockAtomTimes (data := candidate.data) Reduction)
local notation "Boundary" => MoleculeData.layerCutBoundaryPhases Full FullWF layer tau State
  (AssociatedTopologicalReduction.lineParticleEquiv (data := candidate.data) Reduction)
local notation "CutState" => MoleculeData.layerCutAssociatedState Full FullWF layer State Boundary

/-- The existing canonical complete-component realization for exactly
the source-particle restriction already constructed from this candidate. -/
def candidateLayerSourceComponentRealization :
    ComponentRestrictionRealization Cut
      (relative.candidateLayerSourceRestriction layer originalLayer) Components :=
  ComponentRestrictionConstruction.canonicalComponentRestrictionRealization CutWF Components

/-- The literal state of the actual source-particle target, obtained only
from the same candidate geometry and the proved original cut boundary phase. -/
def candidateLayerSourceState : Definition73AllEdgeRealAssociatedVariables d
    (relative.candidateLayerSourceRestriction layer originalLayer).incidence :=
  (relative.candidateLayerSourceComponentRealization layer originalLayer).pullbackAllEdgeRealAssociatedState
    CutState

/-- Every target event clock is the SAME decoded candidate atom clock,
not an assumed ambient-alias clock or a pair-level surrogate. -/
theorem candidateLayerSourceState_atom
    (atom : (relative.candidateLayerSourceRestriction layer originalLayer).incidence.Atom) :
    (relative.candidateLayerSourceState admissible layer originalLayer).2 atom =
      (candidate.reduction.events.eventTime
        (((Full).layerCutAtomEquivIdentity layer).symm
          ((relative.candidateLayerSourceComponentRealization layer originalLayer).atomEquiv.symm atom).1).1 : ℝ) := by
  change (Reduction).absoluteClockAtomTimes _ = _
  rw [CompletedPrescribedCandidateLineRealization.normalizedFreeTailAssociatedAtGrid,
    AssociatedTopologicalReduction.castParticleCount_absoluteClockAtomTimes,
    relative.lineRealization.freeTailAssociatedAtGrid_absoluteClockAtomTimes admissible]

/-- The original candidate C-geometry gives regular contacts for every
target branch presentation, through the existing exact coordinate pullbacks. -/
theorem candidateLayerSourceState_regular
    (presentations : (relative.candidateLayerSourceRestriction layer originalLayer).incidence.Definition73AtomBranchPresentationFamily) :
    ∀ atom, relative.candidateLayerSourceState admissible layer originalLayer ∈
      (presentations atom).definition73RegularContactStateSet epsilon := by
  let originalPresentations := (FullWF).definition73AtomBranchPresentationFamily
  have originalRegular : ∀ atom, State ∈
      (originalPresentations atom).definition73RegularContactStateSet epsilon := by
    apply ((Reduction).absoluteClock_regularContact_iff_overlap_nongrazing originalPresentations).mpr
    intro atom overlap
    have impossible := (candidate.isCMolecule atom).symm.trans overlap
    cases impossible
  let cutPresentations := (CutWF).definition73AtomBranchPresentationFamily
  have cutRegular := (Full).layerCutAssociatedState_regular FullWF layer State Boundary
    originalPresentations originalRegular cutPresentations
  let restriction := relative.candidateLayerSourceComponentRealization layer originalLayer
  intro atom
  exact (restriction.definition73RegularContactStateSet_pullback_iff
    (presentations atom) (cutPresentations (restriction.atomEquiv.symm atom).1)
    CutState epsilon).mpr (cutRegular _)

/-- Original mixed whole geometry supplies strict D for the constructed
target state; no C-only premise is imposed on the original whole molecule. -/
theorem candidateLayerSourceState_timeDomain
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau) :
    (relative.candidateLayerSourceState admissible layer originalLayer).2 ∈
      definition73RealAssociatedTimeDomain
        (relative.candidateLayerSourceRestriction layer originalLayer).layers tau := by
  have originalDomain := relative.lineRealization.normalizedFreeTailAssociatedAtGrid_timeDomain_of_actualReduction
    admissible whole bounded domain
  have cutDomain := (Full).layerCutAssociatedState_timeDomain FullWF layer tau State Boundary originalDomain
  exact (relative.candidateLayerSourceComponentRealization layer originalLayer).pullbackRealAtomTimes_mem_realAssociatedTimeDomain
    tau (CutState).2 cutDomain

/-- Actual candidate event injectivity survives both restrictions, with
no identification of repeated physical pairs or selected original aliases. -/
theorem candidateLayerSourceState_time_injective :
    Function.Injective (relative.candidateLayerSourceState admissible layer originalLayer).2 := by
  have originalDistinct := (Reduction).absoluteClockAtomTimes_injective_of_isCMolecule candidate.isCMolecule
  have cutDistinct := (Full).layerCutAssociatedState_time_injective FullWF layer State Boundary originalDistinct
  let restriction := relative.candidateLayerSourceComponentRealization layer originalLayer
  intro first second equal
  exact restriction.atomEquiv.symm.injective (Subtype.ext (cutDistinct equal))

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
