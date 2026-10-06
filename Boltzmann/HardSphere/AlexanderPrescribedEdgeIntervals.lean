module

public import Boltzmann.HardSphere.AlexanderPrescribedEdgePiece
public import Boltzmann.HardSphere.AlexanderIncomingTimeSlots

/-!
# Actual incoming intervals lie in the constructed named-edge pieces

The already constructed free-flight interval and the named edge realization
have the same physical particle and the same actual temporal approach.
Genuine maximal-piece uniqueness identifies them. Vacant particles instead
share the actual initial time. Thus the selected edge map contains the real
initial, consecutive and final intervals, including every incoming endpoint.
No new realization certificate or exhaustion premise is assumed.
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

local notation "M" => incidence data completed
local notation "clock" => eventTime actual parsed source.parentAcyclic
local notation "pieces" => edgePiece certificate actual parsed source

/-- The actual initial edge contains its whole closed incoming interval,
also when the first actual collision is at zero. -/
theorem edgePiece_contains_initial (line : data.incidence.Line)
    {lower upper : (M).Edge} {start : (M).Atom} (walk : (M).LineTraversal lower start upper)
    (owner : (M).lineOfEdge lower = line)
    (fiber : ∀ atom, atom ∈ walk.atoms ↔ (M).AtomOnLine atom line) :
    Icc 0 (clock start) ⊆ (pieces lower).1.times := by
  obtain ⟨after, split⟩ := walk.exists_atoms_tail
  obtain ⟨flight, conditions, _⟩ := existsUnique_first_maximalFlight
    certificate actual parsed source line walk fiber start after split
  have same : pieces lower = flight := maximalTrajectoryLinearPiece_eq_of_approaches_bottom
    (pieces lower) flight
    ((edgePiece_particle certificate actual parsed source lower).trans
      ((congrArg labels owner).trans conditions.1.symm))
    ((edgePiece_realizes certificate actual parsed source lower).2.1 _ _
      walk.edgeAtAtomOnSide_incoming) conditions.2.2
  rw [same]
  exact conditions.2.1

/-- The actual final edge contains its outgoing-to-incoming final interval.
A collision at the observation itself is retained as an incoming value. -/
theorem edgePiece_contains_final (line : data.incidence.Line)
    {lower upper : (M).Edge} {start : (M).Atom} (walk : (M).LineTraversal lower start upper)
    (owner : (M).lineOfEdge lower = line)
    (fiber : ∀ atom, atom ∈ walk.atoms ↔ (M).AtomOnLine atom line) :
    Ioc (clock walk.lastAtom) T ⊆ (pieces upper).1.times := by
  obtain ⟨before, split⟩ := walk.alexander_atoms_eq_append_last
  obtain ⟨flight, conditions, _⟩ := existsUnique_last_maximalFlight
    certificate actual parsed source line walk fiber before walk.lastAtom split
  have same : pieces upper = flight := maximalTrajectoryLinearPiece_eq_of_approaches_top
    (pieces upper) flight
    ((edgePiece_particle certificate actual parsed source upper).trans
      ((congrArg labels (walk.lineOfEdge_eq_of_mem_edges owner walk.top_mem_edges)).trans
        conditions.1.symm))
    ((edgePiece_realizes certificate actual parsed source upper).2.1 _ _
      walk.edgeAtAtomOnSide_top_lastAtom) conditions.2.2.1
  rw [same]
  exact conditions.2.1

/-- The original bond between consecutive atoms contains the entire real
flight interval, open at the outgoing event and closed at the incoming one. -/
theorem edgePiece_contains_consecutive (line : data.incidence.Line)
    {lower upper : (M).Edge} {start : (M).Atom} (walk : (M).LineTraversal lower start upper)
    (owner : (M).lineOfEdge lower = line)
    (fiber : ∀ atom, atom ∈ walk.atoms ↔ (M).AtomOnLine atom line)
    (before after : List (M).Atom) (first second : (M).Atom)
    (split : walk.atoms = before ++ first :: second :: after)
    {edge : (M).Edge} (member : edge ∈ walk.edges) (endpoints : (M).ParentVia edge second first) :
    Ioc (clock first) (clock second) ⊆ (pieces edge).1.times := by
  obtain ⟨flight, conditions, _⟩ := existsUnique_consecutive_maximalFlight
    certificate actual parsed source line walk fiber before after first second split
  have same : pieces edge = flight := maximalTrajectoryLinearPiece_eq_of_approaches_top
    (pieces edge) flight
    ((edgePiece_particle certificate actual parsed source edge).trans
      ((congrArg labels (walk.lineOfEdge_eq_of_mem_edges owner member)).trans conditions.1.symm))
    ((edgePiece_realizes certificate actual parsed source edge).2.1 _ _ endpoints.2.2)
    conditions.2.2.1
  rw [same]
  exact conditions.2.1

/-- A literal vacant edge contains every incoming observation from zero
through the horizon, not just an unspecified maximal piece of its particle. -/
theorem edgePiece_contains_vacant (line : VacantLine data completed) :
    Icc 0 T ⊆ (pieces (edgeNaming data completed (.inr line))).1.times := by
  let edge := edgeNaming data completed (.inr line)
  obtain ⟨flight, conditions, _⟩ := existsUnique_vacant_maximalFlight
    certificate actual parsed source line
  have same : pieces edge = flight := maximalTrajectoryLinearPiece_eq_of_mem (pieces edge) flight
    ((edgePiece_particle certificate actual parsed source edge).trans
      ((congrArg labels (lineOfEdge_vacant line)).trans conditions.1.symm))
    (zero_mem_edgePiece_of_emptyEnd certificate actual parsed source (edgeForm_vacant line))
    (conditions.2.1 ⟨le_refl 0, zero_le⟩)
  change Icc 0 T ⊆ (pieces edge).1.times
  rw [same]
  exact conditions.2.1

end Boltzmann.Molecule.AlexanderPrescribedPrefix
