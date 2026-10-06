module

public import Boltzmann.Molecule.Section15AssociatedLocalSource
public import Boltzmann.HardSphere.Section15MolecularCollisionBound
public import Boltzmann.HardSphere.Section15LocalSubsystemEvents

/-!
# The actual associated-source collision geometry in Section 15

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24, and Proposition 15.2 through equation (15.6), printed
pages 27--28, 32--33 and 179. The original associated reduction supplies
its own atom/event map and physical particle labels. Exact local-layer
renumbering reuses the prescribed event geometry without changing ANY
raw atom, edge, particle line, trajectory or associated event clock.

The participating set is identified with the actual image of the original
participating lines before bounding its cardinality by the ORIGINAL
bottom-boundary edge count. The resulting actual chronological partition
has at most 2q+1 gaps. Its finite occurrence carrier comes from the same
reduction, not an almost-everywhere regularity statement or a chosen word.

These are event-geometry results, not a BFK bound or a closure of
Proposition 15.2. In particular, the reduction is not asserted to satisfy
E dynamics, exclude ignored contacts, or supply a fixed-table billiard
fragment. No governing-property equality or numerical bound is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}
  (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
  (allC : data.IsCMolecule)

/-- The original associated atom's own event, reused through exact local
layers. The codomain has the unchanged original associated horizon. -/
def associatedAtomEvent (atom : data.incidence.Atom) :
    CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau) :=
  prescribedAtomEvent (reduction.section15LocalCMoleculeView allC)
    reduction.section15LocalPrescribedReduction atom

/-- The adapter is definitionally the ORIGINAL stored collision equivalence,
with only the original atom's proved C-tag added. -/
theorem associatedAtomEvent_eq_original (atom : data.incidence.Atom) :
    associatedAtomEvent reduction allC atom =
      reduction.events.collisionEquiv ⟨atom, allC atom⟩ := rfl

/-- Distinct original atoms give distinct original collision occurrences. -/
theorem associatedAtomEvent_injective :
    Function.Injective (associatedAtomEvent reduction allC) :=
  prescribedAtomEvent_injective (reduction.section15LocalCMoleculeView allC)
    reduction.section15LocalPrescribedReduction

/-- Every actual closed-horizon event is represented by its original atom. -/
theorem associatedAtomEvent_surjective :
    Function.Surjective (associatedAtomEvent reduction allC) :=
  prescribedAtomEvent_surjective (reduction.section15LocalCMoleculeView allC)
    reduction.section15LocalPrescribedReduction

/-- Event times remain the literal clocks stored by the associated source. -/
theorem associatedAtomEvent_time (atom : data.incidence.Atom) :
    (associatedAtomEvent reduction allC atom).time = reduction.events.eventTime atom :=
  prescribedAtomEvent_time (reduction.section15LocalCMoleculeView allC)
    reduction.section15LocalPrescribedReduction atom

/-- The actual selected events are the image of the ORIGINAL atom set. -/
def associatedSelectedEvents (selected : Finset data.incidence.Atom) :
    Finset (CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau)) :=
  prescribedSelectedEvents (reduction.section15LocalCMoleculeView allC)
    reduction.section15LocalPrescribedReduction selected

/-- Exact membership follows the same original atom/event map. -/
theorem associatedAtomEvent_mem_selected
    (selected : Finset data.incidence.Atom) (atom : data.incidence.Atom) :
    associatedAtomEvent reduction allC atom ∈
      associatedSelectedEvents reduction allC selected ↔ atom ∈ selected :=
  prescribedAtomEvent_mem_selected (reduction.section15LocalCMoleculeView allC)
    reduction.section15LocalPrescribedReduction selected atom

/-- The actual event cardinality equals the ORIGINAL atom cardinality. -/
theorem associatedSelectedEvents_card (selected : Finset data.incidence.Atom) :
    (associatedSelectedEvents reduction allC selected).card = selected.card :=
  prescribedSelectedEvents_card (reduction.section15LocalCMoleculeView allC)
    reduction.section15LocalPrescribedReduction selected

/-- Physical participation is original incidence through the label
equivalence DERIVED from this same associated reduction. -/
theorem associatedAtomEvent_touches_iff
    (atom : data.incidence.Atom) (particle : Fin data.incidence.lineCount) :
    actualTouches (associatedAtomEvent reduction allC atom) particle ↔
      data.incidence.AtomOnLine atom (reduction.lineParticleEquiv.symm particle) :=
  prescribedAtomEvent_touches_iff (reduction.section15LocalCMoleculeView allC)
    reduction.section15LocalPrescribedReduction
    (reduction.section15LocalCMoleculeView_particleLabels allC) atom particle

/-- Original particle-line convexity implies convexity along the actual
physical event order; no event correspondence is supplied as an input. -/
theorem associatedSelectedEvents_lineConvex
    (selected : Finset data.incidence.Atom)
    (convex : AtomLineConvex data.incidence selected) :
    LineConvex actualTouches (associatedSelectedEvents reduction allC selected) :=
  prescribedSelectedEvents_lineConvex (reduction.section15LocalCMoleculeView allC)
    reduction.section15LocalPrescribedReduction
    (reduction.section15LocalCMoleculeView_particleLabels allC) selected convex

/-- The participating physical set is exactly the image of the original
participating lines, including their actual labels rather than only a count. -/
theorem associatedSelectedEvents_participating_eq_image
    (selected : Finset data.incidence.Atom) :
    letI := reduction.section15LocalPrescribedReduction.collisionEventFintype
    participatingParticles actualTouches (associatedSelectedEvents reduction allC selected) =
      (data.incidence.section15ParticipatingLines selected).image reduction.lineParticleEquiv :=
  prescribedSelectedEvents_participating_eq_image
    (reduction.section15LocalCMoleculeView allC) reduction.section15LocalPrescribedReduction
    (reduction.section15LocalCMoleculeView_particleLabels allC) selected

/-- The source particle bound uses exactly the ORIGINAL bottom-boundary
edges; local-layer renumbering never changes this carrier or its cardinality. -/
theorem associatedSelectedEvents_participating_card_le
    (selected : Finset data.incidence.Atom) :
    letI := reduction.section15LocalPrescribedReduction.collisionEventFintype
    (participatingParticles actualTouches
      (associatedSelectedEvents reduction allC selected)).card ≤
        (data.incidence.section15BottomBoundary selected).card :=
  prescribedSelectedEvents_participating_card_le
    (reduction.section15LocalCMoleculeView allC) reduction.section15LocalPrescribedReduction
    (reduction.section15LocalCMoleculeView_particleLabels allC) selected

/-- At most 2q+1 genuine chronological gaps, where q is the literal
original bottom-boundary count. This is not a collision-count bound. -/
theorem associatedSelectedEvents_gap_count_le
    (selected : Finset data.incidence.Atom) :
    letI := reduction.section15LocalPrescribedReduction.collisionEventFintype
    (boundaryEvents actualTouches
      (associatedSelectedEvents reduction allC selected)).card + 1 ≤
        2 * (data.incidence.section15BottomBoundary selected).card + 1 := by
  letI := reduction.section15LocalPrescribedReduction.collisionEventFintype
  exact actual_gap_count_le (associatedSelectedEvents reduction allC selected)
    (associatedSelectedEvents_participating_card_le reduction allC selected)

end

end Boltzmann.HardSphere.Section15
