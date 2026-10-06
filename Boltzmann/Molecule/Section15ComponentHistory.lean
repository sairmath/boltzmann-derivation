module

public import Boltzmann.Molecule.Section15ComponentQualification
public import Boltzmann.Molecule.Section15ComponentBoundary
public import Boltzmann.Molecule.ComponentRestrictionPrecedes
public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.HardSphere.Section15MolecularCollisionBound

/-!
# The actual component history embedded in the original prescribed history

Source: Definitions 3.8 and 4.3 and the component use in Section 15.
The target is the canonical restriction to COMPLETE original components.
Its atoms, edges and particle lines embed through the actual inverse carrier
namings. Its events are the SAME prescribed original collision occurrences,
with the same clock and physical particle labels. Exact image statements
retain original event identities, including repeated particle pairs.

This is an embedded history, not a new reduction of the entire spectator-
padded trajectory, not a top-layer restriction and not an E-certificate for
a projected subsystem. No boundary status or time coordinate is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionConstruction
open Boltzmann.HardSphere Boltzmann.HardSphere.Section15
open scoped NNReal
noncomputable section
open Classical

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
  (view : Definition43PositiveCMoleculePrefixView N)
  (components : Finset view.data.incidence.MoleculeComponent)

/-- Physical labels are inherited from the original view, not reidentified
using only a particle count. -/
def section15ComponentParticleEmbedding :
    (componentRestrictionData view.data view.wellFormed components).incidence.Line ↪ Fin N :=
  ((canonicalComponentRestrictionRealization view.wellFormed components).lineEquiv.symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩).trans view.particleLabelEquiv.toEmbedding

/-- No endpoint status changes under the original edge embedding. -/
theorem section15ComponentEdgeEmbedding_form
    (edge : (componentRestrictionData view.data view.wellFormed components).incidence.Edge) :
    (componentRestrictionData view.data view.wellFormed components).incidence.edgeForm edge =
      view.data.incidence.edgeForm ((canonicalComponentRestrictionRealization view.wellFormed components).section15ComponentEdgeEmbedding edge) :=
  section15Component_edgeForm view.wellFormed components edge

/-- Exactly the selected original atoms occur, not merely the same count. -/
theorem section15ComponentAtomEmbedding_range (atom : view.data.incidence.Atom) :
    atom ∈ Set.range ((canonicalComponentRestrictionRealization view.wellFormed components).section15ComponentAtomEmbedding) ↔
      atom ∈ view.data.atomsInMoleculeComponents components := by
  constructor
  · rintro ⟨target, rfl⟩
    exact ((canonicalComponentRestrictionRealization view.wellFormed components).atomEquiv.symm target).2
  · intro member
    refine ⟨(canonicalComponentRestrictionRealization view.wellFormed components).atomEquiv
      ⟨atom, member⟩, ?_⟩
    exact congrArg Subtype.val (Equiv.symm_apply_apply _ _)

/-- Exactly the retained original physical labels occur, spectators excluded
only when their ORIGINAL component was not selected. -/
theorem section15ComponentParticleEmbedding_range (particle : Fin N) :
    particle ∈ Set.range (section15ComponentParticleEmbedding view components) ↔
      view.particleLabelEquiv.symm particle ∈
        view.data.linesInMoleculeComponents view.wellFormed.lineEndWellFormed components := by
  constructor
  · rintro ⟨line, rfl⟩
    simpa only [section15ComponentParticleEmbedding, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Equiv.symm_apply_apply, Function.Embedding.coeFn_mk] using
      ((canonicalComponentRestrictionRealization view.wellFormed components).lineEquiv.symm line).2
  · intro member
    refine ⟨(canonicalComponentRestrictionRealization view.wellFormed components).lineEquiv
      ⟨view.particleLabelEquiv.symm particle, member⟩, ?_⟩
    simp [section15ComponentParticleEmbedding]

variable (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)

/-- Target atoms embed into the literal original closed occurrence carrier. -/
def section15ComponentEventEmbedding :
    (componentRestrictionData view.data view.wellFormed components).incidence.Atom ↪
      CollisionOccurrenceOn epsilon gamma terminal :=
  ((canonicalComponentRestrictionRealization view.wellFormed components).section15ComponentAtomEmbedding).trans
    ⟨prescribedAtomEvent view reduction, prescribedAtomEvent_injective view reduction⟩

/-- The retained event clock is the original prescribed clock. -/
theorem section15ComponentEventEmbedding_time
    (atom : (componentRestrictionData view.data view.wellFormed components).incidence.Atom) :
    (section15ComponentEventEmbedding view components reduction atom).time =
      reduction.events.eventTime ((canonicalComponentRestrictionRealization view.wellFormed components).section15ComponentAtomEmbedding atom) :=
  prescribedAtomEvent_time view reduction _

/-- The image consists precisely of events whose original atom is retained. -/
theorem section15ComponentEventEmbedding_range
    (event : CollisionOccurrenceOn epsilon gamma terminal) :
    event ∈ Set.range (section15ComponentEventEmbedding view components reduction) ↔
      (reduction.events.collisionEquiv.symm event).1 ∈
        view.data.atomsInMoleculeComponents components := by
  constructor
  · rintro ⟨atom, rfl⟩
    change (reduction.events.collisionEquiv.symm
      (reduction.events.collisionEquiv ⟨_, view.isCMolecule _⟩)).1 ∈ _
    rw [Equiv.symm_apply_apply]
    exact ((canonicalComponentRestrictionRealization view.wellFormed components).atomEquiv.symm atom).2
  · intro member
    obtain ⟨atom, same⟩ := (section15ComponentAtomEmbedding_range view components _).mpr member
    refine ⟨atom, ?_⟩
    change prescribedAtomEvent view reduction ((canonicalComponentRestrictionRealization view.wellFormed components).section15ComponentAtomEmbedding atom) = event
    rw [same]
    exact reduction.events.collisionEquiv.apply_symm_apply event

/-- Parent order is proved on the same original event times. -/
theorem section15ComponentEventEmbedding_parent_time
    {parent child : (componentRestrictionData view.data view.wellFormed components).incidence.Atom}
    (related : (componentRestrictionData view.data view.wellFormed components).incidence.Parent
      parent child) :
    (section15ComponentEventEmbedding view components reduction child).time <
      (section15ComponentEventEmbedding view components reduction parent).time := by
  rw [section15ComponentEventEmbedding_time, section15ComponentEventEmbedding_time]
  apply reduction.parent_time_order
  apply ((canonicalComponentRestrictionRealization view.wellFormed components).parent_iff
    ((canonicalComponentRestrictionRealization view.wellFormed components).atomEquiv.symm parent)
    ((canonicalComponentRestrictionRealization view.wellFormed components).atomEquiv.symm child)).mp
  simpa only [Equiv.apply_symm_apply] using related

/-- Actual event participation agrees with the target line incidence under
the SAME original physical label embedding. -/
theorem section15ComponentEventEmbedding_touches_iff
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (atom : (componentRestrictionData view.data view.wellFormed components).incidence.Atom)
    (line : (componentRestrictionData view.data view.wellFormed components).incidence.Line) :
    actualTouches (section15ComponentEventEmbedding view components reduction atom)
        (section15ComponentParticleEmbedding view components line) ↔
      (componentRestrictionData view.data view.wellFormed components).incidence.AtomOnLine atom line := by
  rw [show section15ComponentEventEmbedding view components reduction atom =
    prescribedAtomEvent view reduction ((canonicalComponentRestrictionRealization view.wellFormed components).section15ComponentAtomEmbedding atom) from rfl,
    prescribedAtomEvent_touches_iff view reduction labels]
  have incidence := (canonicalComponentRestrictionRealization view.wellFormed components).atomOnLine_iff
    ((canonicalComponentRestrictionRealization view.wellFormed components).atomEquiv.symm atom)
    ((canonicalComponentRestrictionRealization view.wellFormed components).lineEquiv.symm line)
  simpa only [section15ComponentParticleEmbedding, ComponentRestrictionRealization.section15ComponentAtomEmbedding,
    Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, Function.Embedding.coeFn_mk] using incidence.symm

end
end Boltzmann.Molecule.ComponentRestrictionConstruction
