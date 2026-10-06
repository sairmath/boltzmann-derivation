module

public import Boltzmann.HardSphere.Section5MixedWordTimeDomain
public import Boltzmann.Molecule.ChronologicalStrictPastPrefix

/-!
# Closed history of the actual mixed chronological word

The unchanged original C-prefix phases give the same physical history at
EVERY closed-window query. The original scheduled-frontier incidence bounds
supply its actual gap and time cell, including both endpoints. Selected O
events merely refine these gaps; no history alignment is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (G : Finset (Definition510PossibleOverlap base))
  {epsilon : ℝ} {tau : ℝ≥0} {gamma : RawTrajectory d base.1.data.incidence.lineCount}
  (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau)
  (schedule : base.1.data.incidence.Definition73AtomLinearization)
  (times : (Fin base.1.data.incidence.atomCount ⊕ G) → ℝ≥0)
  (injective : Function.Injective times)

local notation "Word" => originalEventWord base G times injective schedule
local notation "Events" => originalWordEventEquiv base G times injective schedule
local notation "Kinds" => originalWordKinds base G times injective schedule
local notation "State" => originalWordAssociatedState base G reduction schedule times injective
private theorem wordPath {particles : ℕ}
    (word : List {pair : Fin particles × Fin particles // pair.1 ≠ pair.2})
    (kinds : Fin word.length → AtomKind) (layer : ℕ) : (raw word kinds).LinePathWellFormed :=
  (wellFormed word kinds layer).linePathWellFormed
local notation "Path" => wordPath Word Kinds ell
local notation "Presentations" => originalWordPresentations base G schedule times injective
private def sourcePresentations (original : Definition55FullOneLayerCMolecule N ell) :
    original.1.data.incidence.Definition73AtomBranchPresentationFamily :=
  original.1.wellFormed.definition73AtomBranchPresentationFamily
local notation "States" => originalFrontierState reduction schedule (sourcePresentations base) Events

/-- Assemble the actual shared-edge mixed state in the original local clock
and physical particle names. -/
def originalWordLocalAssembly : RawTrajectory d base.1.data.incidence.lineCount :=
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv reduction.realClockOrigin).symm State
  (Path).definition73AssembledTrajectory (physicalCollisionWordLineEquivIdentity Word).symm
    shifted.1 shifted.2

/-- The constructed mixed assembly is the original actual trajectory on
its entire CLOSED physical window, with the same original particle names. -/
theorem originalWordLocalAssembly_eqOn
    (cOrdered : StrictMono (fun atom : Fin base.1.data.incidence.atomCount => times (Sum.inl atom)))
    (cTimes : ∀ atom : Fin base.1.data.incidence.atomCount,
      times (Sum.inl atom) = reduction.events.eventTime (schedule.atomAt atom))
    (named : reduction.lineParticleEquiv = Identity.equivFin) :
    Set.EqOn (originalWordLocalAssembly base G reduction schedule times injective) gamma
      (associatedReductionTimeWindow base.1.data tau) := by
  intro query queryIn
  funext particle
  let localTimes : Definition73RealAtomTimes (raw Word Kinds) := fun atom =>
    (times (Events ((physicalCollisionWordAtomEquivIdentity Word).symm atom)) : ℝ)
  have ordered : ∀ parent child, (raw Word Kinds).Parent parent child →
      localTimes child < localTimes parent := by
    intro parent child related
    exact NNReal.coe_lt_coe.mpr
      (originalWordEventEquiv_time_strictMono base G times injective schedule
        (physicalCollisionWordRawIncidence_eventIndex_lt_of_parent Word parent child related))
  obtain ⟨count, bounded, cut⟩ := RawIncidence.exists_definition73MonotoneRealStrictPastCut
    (fun event : Fin (Word).length => (times (Events event) : ℝ))
    (fun _ _ before => NNReal.coe_le_coe.mpr
      ((originalWordEventEquiv_time_strictMono base G times injective schedule).monotone before))
    (query : ℝ)
  let line := physicalCollisionWordLineEquivIdentity Word particle
  let frontier := (chronologicalSchedule Word Kinds).definition73ScheduledFrontierEdges
    Path Presentations count bounded line
  have actualCut : ∀ atom : (raw Word Kinds).Atom,
      ((chronologicalSchedule Word Kinds).indexOf atom).val < count ↔
        localTimes atom < (query : ℝ) := fun atom => cut _
  have cell := (chronologicalSchedule Word Kinds).definition73ScheduledFrontierEdges_mem_edgeTimeCell
    Path Presentations localTimes query count bounded actualCut line
  have owner := (chronologicalSchedule Word Kinds).lineOfEdge_definition73ScheduledFrontierEdges
    Path Presentations count bounded line
  have phase := edgePhases_scheduledFrontier Word States Kinds
    (originalWord_states_locality base G reduction schedule times injective cOrdered)
    Path Presentations count bounded particle
  have assembled := (Path).definition73AssembledTrajectory_of_mem_edgeTimeCell
    (physicalCollisionWordLineEquivIdentity Word).symm
    (fun edge => Kinetic.freeTransport reduction.realClockOrigin ((State).1 edge))
    localTimes ordered frontier query cell
  rw [owner] at assembled
  simp only [line] at assembled
  erw [Equiv.symm_apply_apply] at assembled
  have originalCut : ∀ atom : base.1.data.incidence.Atom,
      ((Events).symm (Sum.inl (schedule.indexOf atom))).val < count ↔
        (reduction.events.eventTime atom : ℝ) < (query : ℝ) := by
    intro atom
    simpa only [Equiv.apply_symm_apply, cTimes, schedule.atomAt_indexOf] using
      cut ((Events).symm (Sum.inl (schedule.indexOf atom)))
  have original := originalFrontierState_query reduction schedule (sourcePresentations base) Events
    (originalWordEventEquiv_C_strictMono base G times injective schedule cOrdered)
    named count query queryIn originalCut particle
  have clocks : (fun atom : (raw Word Kinds).Atom => (State).2 atom - reduction.realClockOrigin) = localTimes := by
    funext atom
    exact add_sub_cancel_right _ _
  change (Path).definition73AssembledTrajectory (physicalCollisionWordLineEquivIdentity Word).symm
    (fun edge => Kinetic.freeTransport reduction.realClockOrigin ((State).1 edge))
    (fun atom => (State).2 atom - reduction.realClockOrigin) query particle = _
  rw [clocks, assembled, ← Kinetic.freeTransport_add]
  change Kinetic.freeTransport _ (edgePhases Word States Kinds frontier) = _
  rw [phase]
  exact original.symm

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
