module

public import Boltzmann.HardSphere.Section15SubsystemCollisionBound
public import Boltzmann.HardSphere.PrescribedCollisionEventGraph
public import Boltzmann.Molecule.Section15BoundaryLines
public import Mathlib.Data.List.Chain

/-!
# Proposition 15.2 on an actually E-realized C-molecule

Locked source: arXiv:2408.07818v3, Proposition 15.2, printed page 179,
and Definitions 3.5, 3.7--3.8. The supplied objects are the existing
positive C-molecule prefix view, its prescribed topological reduction,
and its actual physical label agreement. The atom map is the reduction's
OWN collision-event equivalence with only the already proved C-tag added.
No new arbitrary atom/event correspondence is supplied.

The particle incidence square comes from the existing physical event-graph
theorem. Strict parent-time order and the original oriented line traversal
transport precisely the source line-convexity condition to the actual
event history. The number q is the cardinality of the ORIGINAL bottom
boundary edge set, and its participating-particle bound is proved using
the actual line image of those edges.

The concluding theorem still requires a pointwise E-dynamics certificate
for this SAME trajectory and the explicit independent subsystem BFK
input. It does not construct such a physical realization for every full
combinatorial C-molecule and must not be registered as unconditional
closure of the paper's Proposition 15.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

/-- The source's exact convexity condition along each original particle
line, with the strict parent-generated order from Definition 3.5. -/
def AtomLineConvex (M : RawIncidence) (selected : Finset M.Atom) : Prop :=
  ∀ ⦃first middle last : M.Atom⦄ ⦃line : M.Line⦄,
    first ∈ selected → last ∈ selected → M.AtomOnLine first line →
    M.AtomOnLine middle line → M.AtomOnLine last line →
    M.Precedes first middle → M.Precedes middle last → middle ∈ selected

private theorem comparable_of_same_line
    {M : RawIncidence} (path : M.LinePathWellFormed)
    (line : M.Line) (first second : M.Atom)
    (firstOn : M.AtomOnLine first line)
    (secondOn : M.AtomOnLine second line) (different : first ≠ second) :
    M.Precedes first second ∨ M.Precedes second first := by
  have nonemptyBottom : M.edgeForm (path.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro emptyBottom
    have member : first ∈ M.atomsOnLine line := (M.mem_atomsOnLine line first).mpr firstOn
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd path line emptyBottom] at member
    exact Finset.notMem_empty first member
  obtain ⟨_, _, walk, _, _, exhaustive⟩ :=
    path.exists_traversal_of_bottom_not_emptyEnd line nonemptyBottom
  have firstMem : first ∈ walk.atoms := List.mem_toFinset.mp
    (M.atomsOnLine_subset_traversal_atoms path line walk exhaustive
      ((M.mem_atomsOnLine line first).mpr firstOn))
  have secondMem : second ∈ walk.atoms := List.mem_toFinset.mp
    (M.atomsOnLine_subset_traversal_atoms path line walk exhaustive
      ((M.mem_atomsOnLine line second).mpr secondOn))
  have chain : walk.atoms.IsChain (Relation.TransGen M.Child) :=
    walk.atoms_isChain_child.imp (fun _ _ step => Relation.TransGen.single step)
  have pairwise : walk.atoms.Pairwise (Relation.TransGen M.Child) :=
    List.isChain_iff_pairwise.mp chain
  obtain ⟨firstIndex, firstReader⟩ := List.mem_iff_get.mp firstMem
  obtain ⟨secondIndex, secondReader⟩ := List.mem_iff_get.mp secondMem
  rcases lt_trichotomy firstIndex secondIndex with earlier | equal | later
  · apply Or.inl
    apply (M.precedes_iff_transGen_child first second).mpr
    simpa only [firstReader, secondReader] using pairwise.rel_get_of_lt earlier
  · exact (different (firstReader.symm.trans
      ((congrArg walk.atoms.get equal).trans secondReader))).elim
  · apply Or.inr
    apply (M.precedes_iff_transGen_child second first).mpr
    simpa only [firstReader, secondReader] using pairwise.rel_get_of_lt later

private theorem actualTouches_iff_pair_member
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {terminal : ℝ≥0}
    (event : CollisionOccurrenceOn epsilon gamma terminal) (particle : Fin N) :
    actualTouches event particle ↔ particle ∈ event.particlePair := by
  obtain ⟨first, second, normal, collision⟩ := event.collisionAt
  rw [event.particlePair_eq_of_collisionAtPair collision, Sym2.mem_iff]
  constructor
  · rintro ⟨other, otherNormal, otherCollision⟩
    rcases otherCollision.eq_or_swap collision with same | swapped
    · exact Or.inl same.1
    · exact Or.inr swapped.1
  · rintro (rfl | rfl)
    · exact ⟨second, normal, collision⟩
    · exact ⟨first, -normal, collision.swap⟩

private theorem lineEndpoints_mem_iff
    {M : RawIncidence} (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) (line : M.Line) :
    line ∈ M.lineEndpoints bottom atom ↔ M.AtomOnLine atom line := by
  rw [← M.mem_linesAtAtom atom line,
    M.linesAtAtom_eq_bottomLinesAtAtom path top bottom atom,
    M.bottomLinesAtAtom_eq_pair bottom atom]
  simp only [RawIncidence.lineEndpoints, Sym2.mem_iff,
    Finset.mem_insert, Finset.mem_singleton]

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
  (view : Definition43PositiveCMoleculePrefixView N)
  (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)

/-- Add only the proved C-tag and use the already stored actual event map. -/
def prescribedAtomEvent (atom : view.data.incidence.Atom) :
    CollisionOccurrenceOn epsilon gamma terminal :=
  reduction.events.collisionEquiv ⟨atom, view.isCMolecule atom⟩

/-- Distinct original atoms keep distinct actual event occurrences. -/
theorem prescribedAtomEvent_injective : Function.Injective (prescribedAtomEvent view reduction) := by
  intro first second equal
  exact congrArg Subtype.val (reduction.events.collisionEquiv.injective equal)

/-- Every actual closed event remains the image of its original C-atom. -/
theorem prescribedAtomEvent_surjective : Function.Surjective (prescribedAtomEvent view reduction) := by
  intro event
  refine ⟨(reduction.events.collisionEquiv.symm event).1, ?_⟩
  exact reduction.events.collisionEquiv.apply_symm_apply event

/-- The atom event has the precise clock stored in the physical reduction. -/
theorem prescribedAtomEvent_time (atom : view.data.incidence.Atom) :
    (prescribedAtomEvent view reduction atom).time = reduction.events.eventTime atom :=
  (reduction.events.collision_time ⟨atom, view.isCMolecule atom⟩).symm

/-- The selected event set is the literal image of the original atom set. -/
def prescribedSelectedEvents (selected : Finset view.data.incidence.Atom) :
    Finset (CollisionOccurrenceOn epsilon gamma terminal) :=
  selected.image (prescribedAtomEvent view reduction)

/-- The actual atom/event map preserves membership exactly. -/
theorem prescribedAtomEvent_mem_selected
    (selected : Finset view.data.incidence.Atom) (atom : view.data.incidence.Atom) :
    prescribedAtomEvent view reduction atom ∈ prescribedSelectedEvents view reduction selected ↔
      atom ∈ selected := by
  constructor
  · intro member
    obtain ⟨other, otherMem, equal⟩ := Finset.mem_image.mp member
    exact (prescribedAtomEvent_injective view reduction equal) ▸ otherMem
  · intro member
    exact Finset.mem_image.mpr ⟨atom, member, rfl⟩

/-- Event counting is original atom counting, not an arbitrary replacement. -/
theorem prescribedSelectedEvents_card (selected : Finset view.data.incidence.Atom) :
    (prescribedSelectedEvents view reduction selected).card = selected.card :=
  Finset.card_image_of_injective _ (prescribedAtomEvent_injective view reduction)

/-- The existing physical event graph identifies participation with the
original particle-line incidence through the SAME physical label map. -/
theorem prescribedAtomEvent_touches_iff
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (atom : view.data.incidence.Atom) (particle : Fin N) :
    actualTouches (prescribedAtomEvent view reduction atom) particle ↔
      view.data.incidence.AtomOnLine atom (view.particleLabelEquiv.symm particle) := by
  rw [actualTouches_iff_pair_member]
  rw [show (prescribedAtomEvent view reduction atom).particlePair = _ from
    prescribedCollisionEvent_particlePair_eq_lineEndpoints view reduction labels
      ⟨atom, view.isCMolecule atom⟩]
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨line, member, equal⟩
    have onLine := (lineEndpoints_mem_iff view.wellFormed.linePathWellFormed
      view.wellFormed.atomsHaveTwoTopPorts view.wellFormed.atomsHaveTwoBottomPorts
      atom line).mp member
    simpa only [← equal, view.particleLabelEquiv.symm_apply_apply] using onLine
  · intro onLine
    exact ⟨view.particleLabelEquiv.symm particle,
      (lineEndpoints_mem_iff view.wellFormed.linePathWellFormed
        view.wellFormed.atomsHaveTwoTopPorts view.wellFormed.atomsHaveTwoBottomPorts
        atom _).mpr onLine, view.particleLabelEquiv.apply_symm_apply particle⟩

private theorem eventTime_lt_of_precedes
    {first second : view.data.incidence.Atom}
    (ordered : view.data.incidence.Precedes first second) :
    reduction.events.eventTime first < reduction.events.eventTime second := by
  change Relation.TransGen view.data.incidence.Parent second first at ordered
  induction ordered using Relation.TransGen.trans_induction_on with
  | single parent => exact reduction.parent_time_order parent
  | trans _ _ left right => exact lt_trans right left

private theorem precedes_of_eventTime_lt_on_line
    {first second : view.data.incidence.Atom} {line : view.data.incidence.Line}
    (firstOn : view.data.incidence.AtomOnLine first line)
    (secondOn : view.data.incidence.AtomOnLine second line)
    (ordered : reduction.events.eventTime first < reduction.events.eventTime second) :
    view.data.incidence.Precedes first second := by
  have different : first ≠ second := fun equal => (lt_irrefl _)
    (equal ▸ ordered)
  rcases comparable_of_same_line view.wellFormed.linePathWellFormed
    line first second firstOn secondOn different with before | after
  · exact before
  · exact (not_lt_of_ge ordered.le (eventTime_lt_of_precedes view reduction after)).elim

/-- The source line-convex atom condition becomes genuine chronological
event convexity, using strict physical parent clocks and line paths. -/
theorem prescribedSelectedEvents_lineConvex
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (selected : Finset view.data.incidence.Atom)
    (convex : AtomLineConvex view.data.incidence selected) :
    LineConvex actualTouches (prescribedSelectedEvents view reduction selected) := by
  intro first middle last particle firstMem lastMem firstTouch middleTouch lastTouch
    firstBefore middleBefore
  obtain ⟨firstAtom, rfl⟩ := prescribedAtomEvent_surjective view reduction first
  obtain ⟨middleAtom, rfl⟩ := prescribedAtomEvent_surjective view reduction middle
  obtain ⟨lastAtom, rfl⟩ := prescribedAtomEvent_surjective view reduction last
  apply (prescribedAtomEvent_mem_selected view reduction selected middleAtom).mpr
  have firstOn := (prescribedAtomEvent_touches_iff view reduction labels firstAtom particle).mp
    firstTouch
  have middleOn := (prescribedAtomEvent_touches_iff view reduction labels middleAtom particle).mp
    middleTouch
  have lastOn := (prescribedAtomEvent_touches_iff view reduction labels lastAtom particle).mp
    lastTouch
  apply convex
    ((prescribedAtomEvent_mem_selected view reduction selected firstAtom).mp firstMem)
    ((prescribedAtomEvent_mem_selected view reduction selected lastAtom).mp lastMem)
    firstOn middleOn lastOn
  · apply precedes_of_eventTime_lt_on_line view reduction firstOn middleOn
    change (prescribedAtomEvent view reduction firstAtom).time <
      (prescribedAtomEvent view reduction middleAtom).time at firstBefore
    simpa only [prescribedAtomEvent_time] using firstBefore
  · apply precedes_of_eventTime_lt_on_line view reduction middleOn lastOn
    change (prescribedAtomEvent view reduction middleAtom).time <
      (prescribedAtomEvent view reduction lastAtom).time at middleBefore
    simpa only [prescribedAtomEvent_time] using middleBefore

/-- Exact identity of the physical participating set with the labeled
original participating lines, before any cardinality comparison. -/
theorem prescribedSelectedEvents_participating_eq_image
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (selected : Finset view.data.incidence.Atom) :
    letI := reduction.collisionEventFintype
    participatingParticles actualTouches (prescribedSelectedEvents view reduction selected) =
      (view.data.incidence.section15ParticipatingLines selected).image
        view.particleLabelEquiv := by
  letI := reduction.collisionEventFintype
  ext particle
  constructor
  · intro member
    obtain ⟨event, eventMem, touch⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨atom, atomMem, rfl⟩ := Finset.mem_image.mp eventMem
    exact Finset.mem_image.mpr ⟨view.particleLabelEquiv.symm particle,
      (view.data.incidence.mem_section15ParticipatingLines selected _).mpr
        ⟨atom, atomMem, (prescribedAtomEvent_touches_iff view reduction labels atom particle).mp touch⟩,
      view.particleLabelEquiv.apply_symm_apply particle⟩
  · intro member
    obtain ⟨line, lineMem, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨atom, atomMem, onLine⟩ :=
      (view.data.incidence.mem_section15ParticipatingLines selected line).mp lineMem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, prescribedAtomEvent view reduction atom,
      (prescribedAtomEvent_mem_selected view reduction selected atom).mpr atomMem, ?_⟩
    apply (prescribedAtomEvent_touches_iff view reduction labels atom _).mpr
    simpa only [view.particleLabelEquiv.symm_apply_apply] using onLine

/-- The source `|B| ≤ q` on actual physical particles and ORIGINAL bottom
edges follows from the proved incidence image, not from a supplied bound. -/
theorem prescribedSelectedEvents_participating_card_le
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (selected : Finset view.data.incidence.Atom) :
    letI := reduction.collisionEventFintype
    (participatingParticles actualTouches (prescribedSelectedEvents view reduction selected)).card ≤
      (view.data.incidence.section15BottomBoundary selected).card := by
  letI := reduction.collisionEventFintype
  rw [prescribedSelectedEvents_participating_eq_image view reduction labels selected,
    Finset.card_image_of_injective _ view.particleLabelEquiv.injective]
  exact view.data.incidence.section15_participatingLines_card_le
    view.wellFormed.linePathWellFormed view.wellFormed.parentAcyclic
    view.wellFormed.atomsHaveTwoTopPorts view.wellFormed.atomsHaveTwoBottomPorts selected

/-- The literal source atom bound for an ACTUALLY E-realized C-molecule.
Its real bottom edges define q, and its own reduction supplies every
event/line correspondence. The E-certificate and external subsystem BFK
remain explicit; no claim of all-molecule realization is made. -/
theorem prescribed_atom_card_le_moleculeCollisionBound
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sameTrajectory : certificate.trajectory = gamma)
    (input : SubintervalSubsystemBFKInput)
    (selected : Finset view.data.incidence.Atom)
    (convex : AtomLineConvex view.data.incidence selected) :
    (selected.card : ℝ) ≤
      moleculeCollisionBound (view.data.incidence.section15BottomBoundary selected).card := by
  subst gamma
  letI := reduction.collisionEventFintype
  have bound := actual_history_card_le_moleculeCollisionBound certificate input
    reduction.dimension_at_least_two (prescribedSelectedEvents view reduction selected)
    (prescribedSelectedEvents_lineConvex view reduction labels selected convex)
    (prescribedSelectedEvents_participating_card_le view reduction labels selected)
  simpa only [prescribedSelectedEvents_card] using bound

end

end Boltzmann.HardSphere.Section15
