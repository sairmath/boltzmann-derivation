module

public import Boltzmann.HardSphere.AlexanderPrescribedEdgeFlightConstruction
public import Boltzmann.HardSphere.AlexanderPrescribedHistoryPrefix

/-!
# The constructed named-edge to physical maximal-piece map

Each named prefix edge chooses its PROVED unique intrinsic flight. Its
owner and every incident atom-side are preserved; actual collision
participation comes from the already proved unordered physical event map.
Thus no realization oracle, anonymous count matching or new physical law
is an input. Uniqueness also makes the result independent of the traversal
or construction used to produce the same intrinsic flight.

For the concrete prescribed history rule, the genuine certificate supplies
the complete actual word and parse at every observation, and hence this
map. This is not yet an injective or exhaustive piece correspondence and
does not identify that rule with the printed layered governing rule.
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

/-- Choose the already constructed unique physical realization of the
literal named edge, retaining its particle and every temporal port side. -/
def edgePiece (edge : (M).Edge) : MaximalTrajectoryLinearPiece certificate.trajectory T :=
  (existsUnique_edgeFlight certificate actual parsed source edge).choose

/-- The selected piece realizes the literal edge, not an anonymous slot. -/
theorem edgePiece_realizes (edge : (M).Edge) :
    AlexanderEdgeFlight M labels clock edge (edgePiece certificate actual parsed source edge) :=
  (existsUnique_edgeFlight certificate actual parsed source edge).choose_spec.1

/-- The actual maximal piece has the original labeled particle owner. -/
theorem edgePiece_particle (edge : (M).Edge) :
    (edgePiece certificate actual parsed source edge).1.particle = labels ((M).lineOfEdge edge) :=
  (edgePiece_realizes certificate actual parsed source edge).1

/-- Every actual edge incidence preserves BOTH its temporal approach and
the physical particle's participation in the same genuine collision. -/
theorem edgePiece_collision_side {edge : (M).Edge} {atom : (M).Atom} {side : Side}
    (incident : (M).EdgeAtAtomOnSide atom side edge) :
    (edgePiece certificate actual parsed source edge).1.ApproachesTimeFromSide side (clock atom) ∧
      ParticleParticipatesInCollisionAt ε certificate.trajectory (clock atom)
        (edgePiece certificate actual parsed source edge).1.particle := by
  refine ⟨(edgePiece_realizes certificate actual parsed source edge).2.1 atom side incident, ?_⟩
  rw [edgePiece_particle]
  apply (atomOnLine_iff_event_participation actual parsed source atom ((M).lineOfEdge edge)).mp
  obtain ⟨port, based, _side, attached⟩ := ((M).edgeAtAtomOnSide_iff _ _ _).mp incident
  exact ⟨port, based, congrArg (M).lineOfEdge attached⟩

/-- An empty edge keeps the actual initial value, including a possible
collision at zero, rather than only the closure of an outgoing germ. -/
theorem zero_mem_edgePiece_of_emptyEnd {edge : (M).Edge} (empty : (M).edgeForm edge = .emptyEnd) :
    0 ∈ (edgePiece certificate actual parsed source edge).1.times :=
  (edgePiece_realizes certificate actual parsed source edge).2.2 empty

/-- Any other construction with these exact edge/port laws gives the SAME
physical piece; no choice of traversal changes the constructed map. -/
theorem edgePiece_eq_of_realizes {edge : (M).Edge}
    {piece : MaximalTrajectoryLinearPiece certificate.trajectory T}
    (realized : AlexanderEdgeFlight M labels clock edge piece) :
    edgePiece certificate actual parsed source edge = piece := by
  have path := linePathWellFormed parsed source.linePathWellFormed source.parentAcyclic
  exact (edgePiece_realizes certificate actual parsed source edge).unique
    path.bondOrientation path.nonemptyEndArity realized

end Boltzmann.Molecule.AlexanderPrescribedPrefix

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.AlexanderPrescribedPrefix

/-- The concrete prescribed dynamics itself supplies the actual incoming
word, source parse and all-edge physical map, with no realization premise. -/
theorem ModifiedDynamicsCertificate.parsedPrescribed_exists_edgePieceMap
    {d : ℕ} {ε : ℝ} {data : MoleculeData}
    {labels : NormalizedLineLabeling data.incidence}
    {Z : Boltzmann.Configuration d data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (alexanderPrescribedHistoryGoverningProperty data labels) Z)
    (source : data.WellFormed) (T : ℝ≥0) :
    ∃ (word : List (AlexanderBackwardPair data.incidence.lineCount)) (completed : AtomSubmolecule data)
        (actual : ActualBackwardCollisionWord ε certificate.trajectory T word)
        (parsed : AlexanderPrescribedWordParse data labels word completed)
        (pieces : (incidence data completed).Edge → MaximalTrajectoryLinearPiece certificate.trajectory T),
      ∀ edge, AlexanderEdgeFlight (incidence data completed) labels
        (eventTime actual parsed source.parentAcyclic) edge (pieces edge) := by
  obtain ⟨word, completed, actual, parsed⟩ := certificate.parsedPrescribed_exists_actualPrefix T
  exact ⟨word, completed, actual, parsed, edgePiece certificate actual parsed source,
    edgePiece_realizes certificate actual parsed source⟩

end Boltzmann.HardSphere
