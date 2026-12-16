module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixEventIncidence

/-!
# Complete chronological event schedules on actual prefix particle lines

The actual constructor walk orders its atoms by the already constructed
physical times. Exact retained-atom coverage and two-way particle incidence
then identify its literal atom list with ALL collisions of that particle
strictly before the observation. The existence theorem constructs this
walk from the source parse and source well-formedness; no schedule, target
path or particle-event exhaustion certificate is added as a premise.

Vacant particles have no earlier collision, including at time zero. This
does not rule out a collision exactly at the incoming observation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {γ : RawTrajectory d data.incidence.lineCount} {T : ℝ≥0}
  {word : List (AlexanderBackwardPair data.incidence.lineCount)}
  {completed : AtomSubmolecule data}

/-- The literal child-to-parent walk is strictly ordered by its real
physical event times, not merely by a chosen atom enumeration. -/
theorem traversal_eventTime_pairwise (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (acyclic : data.incidence.ParentAcyclic)
    {lower upper : (incidence data completed).Edge} {start : (incidence data completed).Atom}
    (walk : (incidence data completed).LineTraversal lower start upper) :
    walk.atoms.Pairwise (fun first second =>
      eventTime actual parsed acyclic first < eventTime actual parsed acyclic second) := by
  have ordered : (walk.atoms.map (eventTime actual parsed acyclic)).IsChain (· < ·) :=
    List.isChain_map_of_isChain _ (fun _ _ step => eventTime_parent_order actual parsed acyclic step)
      walk.atoms_isChain_child
  exact List.pairwise_map.mp (List.isChain_iff_pairwise.mp ordered)

/-- Exact atom coverage gives exact particle-event coverage on the SAME
time map. The list may be any actual presentation with that literal fiber. -/
theorem particleCollision_iff_exists_listAtom
    (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (source : data.WellFormed) (line : data.incidence.Line)
    (atoms : List (incidence data completed).Atom)
    (fiber : ∀ atom, atom ∈ atoms ↔ (incidence data completed).AtomOnLine atom line)
    {t : ℝ≥0} (before : t < T) :
    ParticleCollisionAt ε γ (labels line) t ↔
      ∃ atom ∈ atoms, eventTime actual parsed source.parentAcyclic atom = t := by
  constructor
  · intro physical
    obtain ⟨atom, ⟨onLine, time⟩, _unique⟩ :=
      exists_unique_atom_at_particle_collision actual parsed source line before physical
    exact ⟨atom, (fiber atom).mpr onLine, time⟩
  · rintro ⟨atom, member, time⟩
    have physical := (atomOnLine_iff_event_participation actual parsed source atom line).mp
      ((fiber atom).mp member)
    rw [time] at physical
    exact physical

/-- Every nonvacant particle has a genuine complete source-derived target
walk whose actual ordered atoms exhaust precisely its incoming collisions. -/
theorem exists_eventTraversal (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (source : data.WellFormed) (line : data.incidence.Line)
    (intersects : ∃ atom ∈ completed, data.incidence.AtomOnLine atom line) :
    ∃ (lower upper : (incidence data completed).Edge) (start : (incidence data completed).Atom)
        (walk : (incidence data completed).LineTraversal lower start upper),
      walk.edges.Nodup ∧ walk.atoms.Nodup ∧
      walk.edges.toFinset = (incidence data completed).edgesOfLine line ∧
      (∀ atom, atom ∈ walk.atoms ↔ (incidence data completed).AtomOnLine atom line) ∧
      walk.atoms.Pairwise (fun first second =>
        eventTime actual parsed source.parentAcyclic first <
          eventTime actual parsed source.parentAcyclic second) ∧
      (∀ t < T, ParticleCollisionAt ε γ (labels line) t ↔
        ∃ atom ∈ walk.atoms, eventTime actual parsed source.parentAcyclic atom = t) := by
  obtain ⟨lower, upper, start, walk, edgesNodup, atomsNodup, edges, atomFiber⟩ :=
    exists_traversal_covering_fibers parsed source.linePathWellFormed line intersects
  have fiber : ∀ atom, atom ∈ walk.atoms ↔ (incidence data completed).AtomOnLine atom line := by
    intro atom
    obtain ⟨retained, rfl⟩ := (atomNaming data completed).surjective atom
    exact (atomFiber retained).trans (atomOnLine_naming_iff retained line).symm
  exact ⟨lower, upper, start, walk, edgesNodup, atomsNodup, edges, fiber,
    traversal_eventTime_pairwise actual parsed source.parentAcyclic walk,
    fun _ before => particleCollision_iff_exists_listAtom actual parsed source line
      walk.atoms fiber before⟩

/-- A literal vacant particle has no physical collision before the
incoming observation, including at zero when the observation is positive. -/
theorem vacant_no_particleCollision (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (source : data.WellFormed) (line : VacantLine data completed) {t : ℝ≥0}
    (before : t < T) : ¬ ParticleCollisionAt ε γ (labels line.1) t := by
  intro physical
  obtain ⟨atom, ⟨onLine, _time⟩, _unique⟩ :=
    exists_unique_atom_at_particle_collision actual parsed source line.1 before physical
  exact not_atomOnLine_vacant line atom onLine

end Boltzmann.Molecule.AlexanderPrescribedPrefix
