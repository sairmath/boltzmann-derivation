module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Reconstruction
public import Boltzmann.HardSphere.ExactClusterRecollisionIsomorphism
public import Boltzmann.Molecule.AllODeletionNormalForm

/-!
# The all-O-deletion normal-form boundary in physical equation (5.25)

Every physical equation-(5.25) creation trace reverses to an exact
`AllODeletion` whose terminal object is its fixed C-molecule base with
particle-label set `[N]`.  A
physical isomorphism of two created targets therefore determines a physical
isomorphism of their bases as soon as all-O deletion satisfies the generic
line-coherent normal-form criterion from
`Molecule/AllODeletionNormalForm.lean`.

This file proves that implication.  It does not assert the criterion here,
but the criterion is no longer an open obligation:
`allODeletionIsoNormalFormCriterion_proved`
(`Molecule/ODeletionGlobalConfluence.lean`) establishes it unconditionally
from global confluence of complete O-deletion chains, and
`ExactPenrosePhysicalEquation525ProvedBaseNormalForm.lean` feeds it into the
theorem below.  The premise is kept in this file only as a named interface.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace RawIncidenceIso

/-- Exact incidence renaming preserves and reflects side-resolved incidence
of a retained C-atom with a maximal O-serial edge class. -/
theorem cSkeletonEdgeIncidentAtOnSide_iff
    {source target : RawIncidence} (iso : RawIncidenceIso source target)
    (segment : source.CSkeletonEdge) (atom : source.CAtom) (side : Side) :
    target.CSkeletonEdgeIncidentAtOnSide
        (iso.cSkeletonEdgeEquiv segment) (iso.cAtomEquiv atom).1 side ↔
      source.CSkeletonEdgeIncidentAtOnSide segment atom.1 side := by
  constructor
  · rintro ⟨targetEdge, htargetEdge, htargetIncidence⟩
    let sourceEdge := iso.edgeEquiv.symm targetEdge
    have hsourceEdge : sourceEdge ∈ segment.1 := by
      apply (iso.mem_cSkeletonEdgeEquiv_iff segment sourceEdge).mp
      simpa [sourceEdge] using htargetEdge
    have hsourceIncidence :
        source.EdgeAtAtomOnSide atom.1 side sourceEdge := by
      apply (iso.edgeAtAtomOnSide_iff atom.1 side sourceEdge).mp
      simpa [sourceEdge] using htargetIncidence
    exact ⟨sourceEdge, hsourceEdge, hsourceIncidence⟩
  · rintro ⟨sourceEdge, hsourceEdge, hsourceIncidence⟩
    exact ⟨iso.edgeEquiv sourceEdge,
      (iso.mem_cSkeletonEdgeEquiv_iff segment sourceEdge).mpr hsourceEdge,
      iso.edgeAtAtomOnSide hsourceIncidence⟩

end RawIncidenceIso

namespace AllODeletion

/-! ## C-skeleton normal form across isomorphic sources -/

/-- Canonical C-atom comparison between all-O-deleted terminals of exactly
isomorphic, rather than literally equal, source molecules. -/
def terminalCAtomEquivOfSourceIso
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget) :
    firstTarget.incidence.CAtom ≃ secondTarget.incidence.CAtom :=
  first.cAtomEquiv.symm |>.trans sourceIso.incidenceIso.cAtomEquiv |>.trans
    second.cAtomEquiv

/-- Canonical maximal-segment comparison between all-O-deleted terminals of
exactly isomorphic source molecules. -/
def terminalCSkeletonEdgeEquivOfSourceIso
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget) :
    firstTarget.incidence.CSkeletonEdge ≃
      secondTarget.incidence.CSkeletonEdge :=
  first.cSkeletonEdgeEquiv.symm |>.trans
    sourceIso.incidenceIso.cSkeletonEdgeEquiv |>.trans
      second.cSkeletonEdgeEquiv

/-- The canonical comparison across isomorphic sources preserves every
side-resolved C-skeleton incidence. -/
theorem terminalCSkeletonEdgeIncidentAtOnSide_ofSourceIso_iff
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (segment : firstTarget.incidence.CSkeletonEdge)
    (atom : firstTarget.incidence.CAtom) (side : Side) :
    secondTarget.incidence.CSkeletonEdgeIncidentAtOnSide
        (terminalCSkeletonEdgeEquivOfSourceIso sourceIso first second segment)
        (terminalCAtomEquivOfSourceIso sourceIso first second atom).1 side ↔
      firstTarget.incidence.CSkeletonEdgeIncidentAtOnSide
        segment atom.1 side := by
  let firstSourceSegment := first.cSkeletonEdgeEquiv.symm segment
  let firstSourceAtom := first.cAtomEquiv.symm atom
  have hfirstSegment :
      first.cSkeletonEdgeEquiv firstSourceSegment = segment :=
    first.cSkeletonEdgeEquiv.apply_symm_apply segment
  have hfirstAtom : first.cAtomEquiv firstSourceAtom = atom :=
    first.cAtomEquiv.apply_symm_apply atom
  change
    secondTarget.incidence.CSkeletonEdgeIncidentAtOnSide
        (second.cSkeletonEdgeEquiv
          (sourceIso.incidenceIso.cSkeletonEdgeEquiv firstSourceSegment))
        (second.cAtomEquiv
          (sourceIso.incidenceIso.cAtomEquiv firstSourceAtom)).1 side ↔
      firstTarget.incidence.CSkeletonEdgeIncidentAtOnSide segment atom.1 side
  rw [second.cSkeletonEdgeIncidentAtOnSide_map_iff]
  rw [sourceIso.incidenceIso.cSkeletonEdgeIncidentAtOnSide_iff]
  simpa [hfirstSegment, hfirstAtom] using
    (first.cSkeletonEdgeIncidentAtOnSide_map_iff
      firstSourceSegment firstSourceAtom side).symm

/-- The canonical comparison across isomorphic sources preserves the exact
three-valued post-deletion edge form. -/
theorem terminalCSkeletonEdgeForm_map_ofSourceIso
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (segment : firstTarget.incidence.CSkeletonEdge) :
    secondTarget.incidence.cSkeletonEdgeForm
        second.target_wellFormed.linePathWellFormed
        (terminalCSkeletonEdgeEquivOfSourceIso sourceIso first second segment) =
      firstTarget.incidence.cSkeletonEdgeForm
        first.target_wellFormed.linePathWellFormed segment := by
  let firstSourceSegment := first.cSkeletonEdgeEquiv.symm segment
  have hfirstSegment :
      first.cSkeletonEdgeEquiv firstSourceSegment = segment :=
    first.cSkeletonEdgeEquiv.apply_symm_apply segment
  change
    secondTarget.incidence.cSkeletonEdgeForm
        second.target_wellFormed.linePathWellFormed
        (second.cSkeletonEdgeEquiv
          (sourceIso.incidenceIso.cSkeletonEdgeEquiv firstSourceSegment)) =
      firstTarget.incidence.cSkeletonEdgeForm
        first.target_wellFormed.linePathWellFormed segment
  calc
    _ = secondSource.incidence.cSkeletonEdgeForm
          second.source_wellFormed.linePathWellFormed
          (sourceIso.incidenceIso.cSkeletonEdgeEquiv firstSourceSegment) :=
      second.cSkeletonEdgeForm_map
        (sourceIso.incidenceIso.cSkeletonEdgeEquiv firstSourceSegment)
    _ = firstSource.incidence.cSkeletonEdgeForm
          first.source_wellFormed.linePathWellFormed firstSourceSegment :=
      sourceIso.incidenceIso.cSkeletonEdgeForm_map
        first.source_wellFormed.linePathWellFormed
        second.source_wellFormed.linePathWellFormed firstSourceSegment
    _ = firstTarget.incidence.cSkeletonEdgeForm
          first.target_wellFormed.linePathWellFormed
          (first.cSkeletonEdgeEquiv firstSourceSegment) :=
      (first.cSkeletonEdgeForm_map firstSourceSegment).symm
    _ = _ := by rw [hfirstSegment]

/-- Canonical raw atom comparison between terminal C-molecules of
isomorphic sources. -/
def terminalAtomEquivOfSourceIso
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget) :
    firstTarget.incidence.Atom ≃ secondTarget.incidence.Atom :=
  first.target_isCMolecule.cAtomEquivAtom.symm |>.trans
    (terminalCAtomEquivOfSourceIso sourceIso first second) |>.trans
      second.target_isCMolecule.cAtomEquivAtom

/-- Canonical raw edge comparison between terminal C-molecules of
isomorphic sources. -/
def terminalEdgeEquivOfSourceIso
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget) :
    firstTarget.incidence.Edge ≃ secondTarget.incidence.Edge :=
  first.target_isCMolecule.cSkeletonEdgeEquivEdge.symm |>.trans
    (terminalCSkeletonEdgeEquivOfSourceIso sourceIso first second) |>.trans
      second.target_isCMolecule.cSkeletonEdgeEquivEdge

/-- Across isomorphic sources, the canonical raw atom-edge comparison still
preserves every side-resolved incidence. -/
theorem terminalEdgeAtAtomOnSide_ofSourceIso_iff
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (edge : firstTarget.incidence.Edge)
    (atom : firstTarget.incidence.Atom) (side : Side) :
    secondTarget.incidence.EdgeAtAtomOnSide
        (terminalAtomEquivOfSourceIso sourceIso first second atom) side
        (terminalEdgeEquivOfSourceIso sourceIso first second edge) ↔
      firstTarget.incidence.EdgeAtAtomOnSide atom side edge := by
  let firstCAtom : firstTarget.incidence.CAtom :=
    first.target_isCMolecule.cAtomEquivAtom.symm atom
  let firstSegment : firstTarget.incidence.CSkeletonEdge :=
    first.target_isCMolecule.cSkeletonEdgeEquivEdge.symm edge
  let secondCAtom :=
    terminalCAtomEquivOfSourceIso sourceIso first second firstCAtom
  let secondSegment :=
    terminalCSkeletonEdgeEquivOfSourceIso sourceIso first second firstSegment
  have hfirstSegment : firstSegment =
      firstTarget.incidence.maximalOvSegmentOf edge :=
    first.target_isCMolecule.cSkeletonEdgeEquivEdge_symm_apply edge
  have hsecondSegment :
      secondTarget.incidence.maximalOvSegmentOf
          (second.target_isCMolecule.cSkeletonEdgeEquivEdge secondSegment) =
        secondSegment :=
    second.target_isCMolecule.cSkeletonEdgeEquivEdge.symm_apply_apply
      secondSegment
  change
    secondTarget.incidence.EdgeAtAtomOnSide secondCAtom.1 side
        (second.target_isCMolecule.cSkeletonEdgeEquivEdge secondSegment) ↔
      firstTarget.incidence.EdgeAtAtomOnSide atom side edge
  have hsecondIncidence :=
    RawIncidence.IsCMolecule.cSkeletonEdgeIncidentAtOnSide_maximalOvSegmentOf_iff
      second.target_isCMolecule
      (second.target_isCMolecule.cSkeletonEdgeEquivEdge secondSegment)
      secondCAtom.1 side
  rw [← hsecondIncidence, hsecondSegment]
  rw [terminalCSkeletonEdgeIncidentAtOnSide_ofSourceIso_iff]
  rw [hfirstSegment]
  exact
    RawIncidence.IsCMolecule.cSkeletonEdgeIncidentAtOnSide_maximalOvSegmentOf_iff
      first.target_isCMolecule edge atom side

/-- Across isomorphic sources, the canonical raw edge comparison preserves
port arity. -/
theorem terminalPortsOfEdgeCard_ofSourceIso_eq
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (edge : firstTarget.incidence.Edge) :
    (secondTarget.incidence.portsOfEdge
      (terminalEdgeEquivOfSourceIso sourceIso first second edge)).card =
        (firstTarget.incidence.portsOfEdge edge).card := by
  let firstSegment := firstTarget.incidence.maximalOvSegmentOf edge
  let secondSegment := secondTarget.incidence.maximalOvSegmentOf
    (terminalEdgeEquivOfSourceIso sourceIso first second edge)
  have hfirstSegment :
      first.target_isCMolecule.cSkeletonEdgeEquivEdge.symm edge =
        firstSegment :=
    first.target_isCMolecule.cSkeletonEdgeEquivEdge_symm_apply edge
  have hsecondSegment : secondSegment =
      terminalCSkeletonEdgeEquivOfSourceIso sourceIso first second
        firstSegment := by
    change
      second.target_isCMolecule.cSkeletonEdgeEquivEdge.symm
          (second.target_isCMolecule.cSkeletonEdgeEquivEdge
            (terminalCSkeletonEdgeEquivOfSourceIso sourceIso first second
              (first.target_isCMolecule.cSkeletonEdgeEquivEdge.symm edge))) =
        terminalCSkeletonEdgeEquivOfSourceIso sourceIso first second
          firstSegment
    rw [second.target_isCMolecule.cSkeletonEdgeEquivEdge.symm_apply_apply,
      hfirstSegment]
  have hform :
      secondTarget.incidence.cSkeletonEdgeForm
          second.target_wellFormed.linePathWellFormed secondSegment =
        firstTarget.incidence.cSkeletonEdgeForm
          first.target_wellFormed.linePathWellFormed firstSegment := by
    rw [hsecondSegment]
    exact terminalCSkeletonEdgeForm_map_ofSourceIso
      sourceIso first second firstSegment
  have hslots :=
    RawIncidence.cSkeletonEndpointSlotNumber_eq_of_edgeForm_eq
      first.target_wellFormed.linePathWellFormed
      second.target_wellFormed.linePathWellFormed
      firstSegment secondSegment hform
  calc
    _ = secondTarget.incidence.cSkeletonEndpointSlotNumber
          second.target_wellFormed.linePathWellFormed secondSegment :=
      (RawIncidence.IsCMolecule.cSkeletonEndpointSlotNumber_maximalOvSegmentOf
        second.target_isCMolecule
        second.target_wellFormed.linePathWellFormed
        (terminalEdgeEquivOfSourceIso sourceIso first second edge)).symm
    _ = firstTarget.incidence.cSkeletonEndpointSlotNumber
          first.target_wellFormed.linePathWellFormed firstSegment := hslots
    _ = _ :=
      RawIncidence.IsCMolecule.cSkeletonEndpointSlotNumber_maximalOvSegmentOf
        first.target_isCMolecule
        first.target_wellFormed.linePathWellFormed edge

/-- For full terminal molecules, the canonical raw edge comparison across
isomorphic sources preserves the exact raw edge form. -/
theorem terminalEdgeForm_map_ofSourceIso_of_full
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (firstFull : firstTarget.incidence.IsFull)
    (secondFull : secondTarget.incidence.IsFull)
    (edge : firstTarget.incidence.Edge) :
    secondTarget.incidence.edgeForm
        (terminalEdgeEquivOfSourceIso sourceIso first second edge) =
      firstTarget.incidence.edgeForm edge := by
  exact
    RawIncidence.LinePathWellFormed.edgeForm_eq_of_ports_card_eq_of_full
      first.target_wellFormed.linePathWellFormed
      second.target_wellFormed.linePathWellFormed
      firstFull secondFull edge
      (terminalEdgeEquivOfSourceIso sourceIso first second edge)
      (terminalPortsOfEdgeCard_ofSourceIso_eq sourceIso first second edge)

end AllODeletion

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- What is already recoverable unconditionally from physically isomorphic
equation-(5.25) targets: the two C-molecule bases have equivalent retained
C-atoms and maximal-segment edge identities, with exact side-resolved
incidence and the three-valued post-deletion edge form.

This theorem deliberately stops before a `MoleculeDataIso`.  In particular,
`CSkeletonEdgeForm.nonemptyEnd` does not distinguish free from fixed ends,
and the statement does not yet supply raw port, line, layer, or initial-link
maps. -/
theorem definition510Equation525PhysicalBaseCSkeletonNormalForm
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (targetsEquivalent : PhysicalLabeledMoleculeEquivalent
      (definition510Equation525PhysicalForget first).1
      (definition510Equation525PhysicalForget second).1) :
    let firstBase :=
      definition510Equation525PhysicalUnderlyingBase first.1
    let secondBase :=
      definition510Equation525PhysicalUnderlyingBase second.1
    ∃ atomEquiv : firstBase.1.data.incidence.CAtom ≃
        secondBase.1.data.incidence.CAtom,
      ∃ edgeEquiv : firstBase.1.data.incidence.CSkeletonEdge ≃
          secondBase.1.data.incidence.CSkeletonEdge,
        (∀ (edge : firstBase.1.data.incidence.CSkeletonEdge)
            (atom : firstBase.1.data.incidence.CAtom) (side : Side),
          secondBase.1.data.incidence.CSkeletonEdgeIncidentAtOnSide
              (edgeEquiv edge) (atomEquiv atom).1 side ↔
            firstBase.1.data.incidence.CSkeletonEdgeIncidentAtOnSide
              edge atom.1 side) ∧
        (∀ edge : firstBase.1.data.incidence.CSkeletonEdge,
          secondBase.1.data.incidence.cSkeletonEdgeForm
              secondBase.1.wellFormed.linePathWellFormed
              (edgeEquiv edge) =
            firstBase.1.data.incidence.cSkeletonEdgeForm
              firstBase.1.wellFormed.linePathWellFormed edge) := by
  rcases targetsEquivalent with ⟨targetIso⟩
  rcases first.2.2.2 with ⟨firstSchedule, ⟨firstTrace⟩⟩
  rcases second.2.2.2 with ⟨secondSchedule, ⟨secondTrace⟩⟩
  let firstDeletion := firstTrace.allODeletion
  let secondDeletion := secondTrace.allODeletion
  let atomEquiv := AllODeletion.terminalCAtomEquivOfSourceIso
    targetIso.dataIso firstDeletion secondDeletion
  let edgeEquiv := AllODeletion.terminalCSkeletonEdgeEquivOfSourceIso
    targetIso.dataIso firstDeletion secondDeletion
  refine ⟨atomEquiv, edgeEquiv, ?_, ?_⟩
  · intro edge atom side
    exact
      AllODeletion.terminalCSkeletonEdgeIncidentAtOnSide_ofSourceIso_iff
        targetIso.dataIso firstDeletion secondDeletion edge atom side
  · intro edge
    exact AllODeletion.terminalCSkeletonEdgeForm_map_ofSourceIso
      targetIso.dataIso firstDeletion secondDeletion edge

/-- The generic line-coherent all-O normal-form criterion implies exactly
the base-normal-form conjunct isolated in the physical equation-(5.25)
reconstruction boundary. -/
theorem definition510Equation525PhysicalBaseNormalFormCriterion_of_allODeletionIsoNormalForm
    (criterion : AllODeletionIsoNormalFormCriterion)
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalBaseNormalFormCriterion
      N ell s parameters s_le_N := by
  intro first second targetsEquivalent
  rcases targetsEquivalent with ⟨targetIso⟩
  rcases first.2.2.2 with ⟨firstSchedule, ⟨firstTrace⟩⟩
  rcases second.2.2.2 with ⟨secondSchedule, ⟨secondTrace⟩⟩
  exact physicalLabeledMoleculeEquivalent_of_allODeletionIsoNormalForm
    criterion targetIso firstTrace.allODeletion secondTrace.allODeletion
    (fun line ↦ firstTrace.label_allODeletion_lineEquiv line)
    (fun line ↦ secondTrace.label_allODeletion_lineEquiv line)

end

end Boltzmann.HardSphere
