module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixEventGaps
public import Boltzmann.HardSphere.AlexanderInitialMaximalFlight

/-!
# Actual maximal physical flights for a complete prescribed-prefix line

For a genuine modified-dynamics certificate, the proved particle-event
gaps integrate by its EXISTING pointwise hard-sphere law. Actual position
continuity and left velocity continuity then supply the incoming endpoints.
Each consecutive gap, initial interval, final interval and vacant particle
has one unique GLOBAL maximal containing flight with the correct temporal
approaches. The initial zero-time case is not discarded.

The complete walk and its exact atom fiber are constructed by
`exists_eventTraversal`. For the concrete oracle-free prescribed rule,
`parsedPrescribed_exists_actualPrefix` constructs the word and parse too.
No new physical certificate field, free-flight premise, finiteness bound,
maximal-piece oracle or cardinality-based identification is supplied here.
The actual certificate keeps its Euclidean dimension-at-least-two and
positive-diameter fields. These local containing-piece theorems do not yet
assert a bijection with the full CLOSED-horizon piece carrier, whose outgoing
terminal germs remain a separate endpoint issue.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere Set

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d data.incidence.lineCount ε}
  {Z : Boltzmann.Configuration d data.incidence.lineCount}
  (certificate : ModifiedDynamicsCertificate ε Pro Z)
  {T : ℝ≥0} {word : List (AlexanderBackwardPair data.incidence.lineCount)}
  {completed : AtomSubmolecule data}
  (actual : ActualBackwardCollisionWord ε certificate.trajectory T word)
  (parsed : AlexanderPrescribedWordParse data labels word completed) (source : data.WellFormed)

local notation "clock" => eventTime actual parsed source.parentAcyclic

/-- Consecutive atoms determine exactly one actual maximal physical flight
approaching the earlier atom from the top and the later atom from the bottom. -/
theorem existsUnique_consecutive_maximalFlight (line : data.incidence.Line)
    {lower upper : (incidence data completed).Edge} {start : (incidence data completed).Atom}
    (walk : (incidence data completed).LineTraversal lower start upper)
    (fiber : ∀ atom, atom ∈ walk.atoms ↔ (incidence data completed).AtomOnLine atom line)
    (before after : List (incidence data completed).Atom)
    (first second : (incidence data completed).Atom)
    (split : walk.atoms = before ++ first :: second :: after) :
    ∃! piece : MaximalTrajectoryLinearPiece certificate.trajectory T,
      piece.1.particle = labels line ∧ Ioc (clock first) (clock second) ⊆ piece.1.times ∧
      piece.1.ApproachesTimeFromSide .top (clock first) ∧
      piece.1.ApproachesTimeFromSide .bottom (clock second) := by
  have gap := particleCollisionFree_between_consecutive actual parsed source line walk fiber
    before after first second split
  have incoming := (certificate.freeFlightTrajectory (labels line) gap).alexander_Ioc gap.1
    (certificate.admissible.positionContinuous (labels line))
    (certificate.admissible.velocityLeftContinuous (labels line) (clock second))
  obtain ⟨piece, ⟨owner, contains⟩, unique⟩ :=
    alexander_existsUnique_maximalPiece_of_Ioc_flight incoming gap.1
      (eventTime_lt actual parsed source.parentAcyclic second).le
  exact ⟨piece, ⟨owner, contains, piece.1.alexander_approaches_of_Ioc_subset gap.1 contains⟩,
    fun other condition => unique other ⟨condition.1, condition.2.1⟩⟩

/-- The last atom's outgoing flight contains the actual incoming phase
at the observation, even when that observation itself is a collision. -/
theorem existsUnique_last_maximalFlight (line : data.incidence.Line)
    {lower upper : (incidence data completed).Edge} {start : (incidence data completed).Atom}
    (walk : (incidence data completed).LineTraversal lower start upper)
    (fiber : ∀ atom, atom ∈ walk.atoms ↔ (incidence data completed).AtomOnLine atom line)
    (before : List (incidence data completed).Atom) (last : (incidence data completed).Atom)
    (split : walk.atoms = before ++ [last]) :
    ∃! piece : MaximalTrajectoryLinearPiece certificate.trajectory T,
      piece.1.particle = labels line ∧ Ioc (clock last) T ⊆ piece.1.times ∧
      piece.1.ApproachesTimeFromSide .top (clock last) ∧
      piece.1.ApproachesTimeFromSide .bottom T := by
  have gap := particleCollisionFree_after_last actual parsed source line walk fiber before last split
  have incoming := (certificate.freeFlightTrajectory (labels line) gap).alexander_Ioc gap.1
    (certificate.admissible.positionContinuous (labels line))
    (certificate.admissible.velocityLeftContinuous (labels line) T)
  obtain ⟨piece, ⟨owner, contains⟩, unique⟩ :=
    alexander_existsUnique_maximalPiece_of_Ioc_flight incoming gap.1 (le_refl T)
  exact ⟨piece, ⟨owner, contains, piece.1.alexander_approaches_of_Ioc_subset gap.1 contains⟩,
    fun other condition => unique other ⟨condition.1, condition.2.1⟩⟩

/-- The actual first atom has its unique incoming maximal flight, including
the literal initial phase when the first collision occurs at zero. -/
theorem existsUnique_first_maximalFlight (line : data.incidence.Line)
    {lower upper : (incidence data completed).Edge} {start : (incidence data completed).Atom}
    (walk : (incidence data completed).LineTraversal lower start upper)
    (fiber : ∀ atom, atom ∈ walk.atoms ↔ (incidence data completed).AtomOnLine atom line)
    (first : (incidence data completed).Atom) (after : List (incidence data completed).Atom)
    (split : walk.atoms = first :: after) :
    ∃! piece : MaximalTrajectoryLinearPiece certificate.trajectory T,
      piece.1.particle = labels line ∧ Icc 0 (clock first) ⊆ piece.1.times ∧
        piece.1.ApproachesTimeFromSide .bottom (clock first) :=
  alexander_existsUnique_initial_maximalFlight certificate.admissible certificate.freeFlightTrajectory
    (labels line) (eventTime_lt actual parsed source.parentAcyclic first).le
    (fun _ before => no_particleCollision_before_first actual parsed source line walk fiber
      first after split before)

include actual parsed source in
/-- A genuinely vacant particle retains its actual initial phase and the
entire incoming observation in one unique maximal flight, also when `T=0`. -/
theorem existsUnique_vacant_maximalFlight (line : VacantLine data completed) :
    ∃! piece : MaximalTrajectoryLinearPiece certificate.trajectory T,
      piece.1.particle = labels line.1 ∧ Icc 0 T ⊆ piece.1.times ∧
        piece.1.ApproachesTimeFromSide .bottom T :=
  alexander_existsUnique_initial_maximalFlight certificate.admissible certificate.freeFlightTrajectory
    (labels line.1) (le_refl T)
    (fun _ before => vacant_no_particleCollision actual parsed source line before)

end Boltzmann.Molecule.AlexanderPrescribedPrefix
