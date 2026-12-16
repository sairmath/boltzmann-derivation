module

public import Boltzmann.HardSphere.AlexanderIncomingEdgeEquiv
public import Boltzmann.Molecule.CMoleculeCSkeleton

/-!
# Actual maximal ov-segments and incoming maximal physical pieces

The constructed prefix is PROVED to contain only C-atoms. Its existing
literal singleton-segment equivalence therefore transports the genuine
named-edge physical equivalence, without collapsing any distinct edges or
matching cardinalities. Every raw edge contained in a represented segment
gives precisely the same previously constructed physical piece. Particle
identity, all local port sides and actual collision participation survive.

The codomain remains the explicit INCOMING physical carrier. This is not
the closed-terminal TopologicalReduction: outgoing terminal germs, physical
observation layers and the printed governing-rule comparison remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d data.incidence.lineCount ε}
  {Z : Boltzmann.Configuration d data.incidence.lineCount}
  (certificate : ModifiedDynamicsCertificate ε Pro Z)
  {T : ℝ≥0} {word : List (AlexanderBackwardPair data.incidence.lineCount)}
  {completed : AtomSubmolecule data}
  (actual : ActualBackwardCollisionWord ε certificate.trajectory T word)
  (parsed : AlexanderPrescribedWordParse data labels word completed) (source : data.WellFormed)

local notation "M" => incidence data completed
local notation "clock" => eventTime actual parsed source.parentAcyclic
local notation "pieces" => edgePiece certificate actual parsed source

/-- Genuine represented maximal ov-segments correspond to the actual
incoming maximal physical pieces, using the proved C-only prefix property. -/
def incomingSegmentPieceEquiv :
    (M).MaximalOvSegment ≃ AlexanderIncomingMaximalPiece certificate.trajectory T :=
  let allC : (M).IsCMolecule :=
    ambientLayerMolecule_isCMolecule parsed source.linePathWellFormed source.parentAcyclic
  allC.cSkeletonEdgeEquivEdge.trans (incomingEdgePieceEquiv certificate actual parsed source)

/-- Every literal edge of the actual maximal segment selects exactly its
already constructed physical piece. No representative changes its identity. -/
theorem incomingSegmentPieceEquiv_of_mem (segment : (M).MaximalOvSegment)
    {edge : (M).Edge} (member : edge ∈ segment.1) :
    (incomingSegmentPieceEquiv certificate actual parsed source segment).1 = pieces edge := by
  let allC : (M).IsCMolecule :=
    ambientLayerMolecule_isCMolecule parsed source.linePathWellFormed source.parentAcyclic
  have representative : allC.cSkeletonEdgeRepresentative segment = edge :=
    (allC.sameMaximalOvSegment_iff_eq _ _).mp
      ((M).sameMaximalOvSegment_of_mem_maximalOvSegment segment
        (allC.cSkeletonEdgeRepresentative_mem segment) member)
  change pieces (allC.cSkeletonEdgeRepresentative segment) = pieces edge
  exact congrArg pieces representative

/-- The incoming segment map retains the owner, every temporal port and
the actual initial anchor of each edge in its literal segment carrier. -/
theorem incomingSegmentPieceEquiv_realizes_of_mem (segment : (M).MaximalOvSegment)
    {edge : (M).Edge} (member : edge ∈ segment.1) :
    AlexanderEdgeFlight M labels clock edge
      (incomingSegmentPieceEquiv certificate actual parsed source segment).1 := by
  rw [incomingSegmentPieceEquiv_of_mem certificate actual parsed source segment member]
  exact edgePiece_realizes certificate actual parsed source edge

/-- A genuine segment incidence maps to the SAME physical collision on
the SAME temporal side, with the actual participating particle retained. -/
theorem incomingSegmentPieceEquiv_collision_side (segment : (M).MaximalOvSegment)
    {atom : (M).Atom} {side : Side} (incident : segment.IncidentAtOnSide atom side) :
    (incomingSegmentPieceEquiv certificate actual parsed source segment).1.1.ApproachesTimeFromSide
        side (clock atom) ∧
      ParticleParticipatesInCollisionAt ε certificate.trajectory (clock atom)
        (incomingSegmentPieceEquiv certificate actual parsed source segment).1.1.particle := by
  obtain ⟨edge, member, edgeIncidence⟩ := incident
  rw [incomingSegmentPieceEquiv_of_mem certificate actual parsed source segment member]
  exact edgePiece_collision_side certificate actual parsed source edgeIncidence

end Boltzmann.Molecule.AlexanderPrescribedPrefix

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.AlexanderPrescribedPrefix

/-- The concrete actual prescribed dynamics constructs its incoming
maximal-segment/physical-piece equivalence at every observation, preserving
each member edge's particle, temporal ports and empty initial anchor. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_incomingSegmentEquiv
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    (source : data.WellFormed) (T : ℝ≥0) :
    ∃ (word : List (AlexanderBackwardPair data.incidence.lineCount)) (completed : AtomSubmolecule data)
        (actual : ActualBackwardCollisionWord ε certificate.trajectory T word)
        (parsed : AlexanderPrescribedWordParse data labels word completed)
        (equiv : (incidence data completed).MaximalOvSegment ≃
          AlexanderIncomingMaximalPiece certificate.trajectory T),
      ∀ segment edge, edge ∈ segment.1 → AlexanderEdgeFlight (incidence data completed) labels
        (eventTime actual parsed source.parentAcyclic) edge (equiv segment).1 := by
  obtain ⟨word, completed, actual, parsed⟩ := certificate.parsedPrescribed_exists_actualPrefix T
  exact ⟨word, completed, actual, parsed, incomingSegmentPieceEquiv certificate actual parsed source,
    fun segment _ member => incomingSegmentPieceEquiv_realizes_of_mem
      certificate actual parsed source segment member⟩

end Boltzmann.HardSphere
