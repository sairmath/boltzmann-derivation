module

public import Boltzmann.HardSphere.PhysicalCollisionWordActualStructure
public import Boltzmann.Molecule.PhysicalCollisionWordLinePath
public import Boltzmann.HardSphere.Section15ActualComponentCollisionBound
public import Boltzmann.Molecule.Section15ComponentConvex

/-!
# Original physical events of the canonical word, without a grid reduction

Source: (5.96)--(5.97) and Proposition 15.2. The canonical word's own
atom/occurrence equivalence supplies the event map on the SAME original
trajectory. At a noncollision query it exhausts the closed history.
Clocks and physical particle labels are literal. Line-convex selections
therefore become line-convex actual event sets; their participating
particles are the image of their original participating lines.

No prescribed reduction, free-continuation E certificate, grid equality,
or assertion that Q support consists of E-trajectories is used here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.RegularTrajectoryOn
noncomputable section
open Classical Boltzmann.Molecule Section15
open scoped NNReal

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon gamma query)

local notation "M" => physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs

/-- The canonical word's own event, retaining the original closed carrier. -/
def section15WordAtomEvent (atom : (M).Atom) : CollisionOccurrenceOn epsilon gamma query :=
  (regular.strictPastCollisionWordAtomOccurrenceEquiv
    ⟨atom, physicalCollisionWordRawIncidence_isCMolecule _ atom⟩).1

theorem section15WordAtomEvent_time (atom : (M).Atom) :
    (regular.section15WordAtomEvent atom).time = regular.strictPastCollisionWordAtomTime atom := rfl

theorem section15WordAtomEvent_injective : Function.Injective regular.section15WordAtomEvent := by
  intro first second equal
  exact regular.strictPastCollisionWordAtomTime_injective
    (congrArg (fun event : CollisionOccurrenceOn epsilon gamma query => event.time) equal)

/-- No terminal event is silently omitted: endpoint noncollision is explicit. -/
theorem section15WordAtomEvent_surjective (noTerminal : ¬ CollisionAt epsilon gamma query) :
    Function.Surjective regular.section15WordAtomEvent := by
  intro event
  have before : event.time < query := lt_of_le_of_ne event.time_mem_window.2
    (fun equal => noTerminal (equal ▸ event.collisionAt))
  refine ⟨(regular.strictPastCollisionWordAtomOccurrenceEquiv.symm ⟨event, before⟩).1, ?_⟩
  exact congrArg Subtype.val
    (regular.strictPastCollisionWordAtomOccurrenceEquiv.apply_symm_apply ⟨event, before⟩)

/-- Exact physical incidence, not a numerical particle-count premise. -/
theorem section15WordAtomEvent_touches_iff (atom : (M).Atom) (particle : Fin N) :
    actualTouches (regular.section15WordAtomEvent atom) particle ↔
      (M).AtomOnLine atom (regular.strictPastCollisionWordLineLabeling.symm particle) := by
  obtain ⟨index, rfl⟩ := (physicalCollisionWordAtomEquivIdentity
    regular.strictPastCollisionOrderedPairs).surjective atom
  have pair := regular.strictPastCollisionWordAtomOccurrenceEquiv_particlePair
    ⟨physicalCollisionWordAtomEquivIdentity regular.strictPastCollisionOrderedPairs index,
      physicalCollisionWordRawIncidence_isCMolecule _ _⟩
  simp only [Equiv.symm_apply_apply, physicalCollisionWordRawIncidence_port_owner,
    strictPastCollisionWordLineLabeling_naming] at pair
  rw [section15ActualTouches_iff_particlePair]
  dsimp only [section15WordAtomEvent]
  rw [← pair]
  rw [← (M).mem_lineEndpoints_iff_atomOnLine
    (physicalCollisionWordRawIncidence_linePathWellFormed _)
    (physicalCollisionWordRawIncidence_atomsHaveTwoTopPorts _)
    (physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts _),
    physicalCollisionWordRawIncidence_lineEndpoints]
  change particle ∈ Sym2.mk (regular.strictPastCollisionOrderedPairs.get index).1.1
      (regular.strictPastCollisionOrderedPairs.get index).1.2 ↔
    (physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs) particle ∈
      Sym2.mk ((physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs)
        (regular.strictPastCollisionOrderedPairs.get index).1.1)
        ((physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs)
          (regular.strictPastCollisionOrderedPairs.get index).1.2)
  rw [Sym2.mem_iff, Sym2.mem_iff]
  simp only [Equiv.apply_eq_iff_eq]

/-- The selected occurrence set is precisely the image of the original atoms. -/
def section15WordSelectedEvents (selected : Finset (M).Atom) :
    Finset (CollisionOccurrenceOn epsilon gamma query) :=
  selected.image regular.section15WordAtomEvent

theorem section15WordAtomEvent_mem_selected (selected : Finset (M).Atom) (atom : (M).Atom) :
    regular.section15WordAtomEvent atom ∈ regular.section15WordSelectedEvents selected ↔
      atom ∈ selected := by
  constructor
  · intro member
    obtain ⟨other, otherMem, equal⟩ := Finset.mem_image.mp member
    exact (regular.section15WordAtomEvent_injective equal) ▸ otherMem
  · intro member
    exact Finset.mem_image.mpr ⟨atom, member, rfl⟩

theorem section15WordSelectedEvents_card (selected : Finset (M).Atom) :
    (regular.section15WordSelectedEvents selected).card = selected.card :=
  Finset.card_image_of_injective _ regular.section15WordAtomEvent_injective

private theorem same_line_comparable {raw : RawIncidence} (path : raw.LinePathWellFormed)
    (line : raw.Line) (first second : raw.Atom)
    (firstOn : raw.AtomOnLine first line) (secondOn : raw.AtomOnLine second line)
    (different : first ≠ second) : raw.Precedes first second ∨ raw.Precedes second first := by
  have nonemptyBottom : raw.edgeForm (path.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro emptyBottom
    have member := (raw.mem_atomsOnLine line first).mpr firstOn
    rw [raw.atomsOnLine_eq_empty_of_bottom_emptyEnd path line emptyBottom] at member
    exact Finset.notMem_empty first member
  obtain ⟨_, _, walk, _, _, exhaustive⟩ := path.exists_traversal_of_bottom_not_emptyEnd line nonemptyBottom
  have firstMem := List.mem_toFinset.mp (raw.atomsOnLine_subset_traversal_atoms path line walk
    exhaustive ((raw.mem_atomsOnLine line first).mpr firstOn))
  have secondMem := List.mem_toFinset.mp (raw.atomsOnLine_subset_traversal_atoms path line walk
    exhaustive ((raw.mem_atomsOnLine line second).mpr secondOn))
  have chain : walk.atoms.IsChain (Relation.TransGen raw.Child) :=
    walk.atoms_isChain_child.imp (fun _ _ step => Relation.TransGen.single step)
  have pairwise := List.isChain_iff_pairwise.mp chain
  obtain ⟨firstIndex, firstReader⟩ := List.mem_iff_get.mp firstMem
  obtain ⟨secondIndex, secondReader⟩ := List.mem_iff_get.mp secondMem
  rcases lt_trichotomy firstIndex secondIndex with earlier | equal | later
  · exact Or.inl ((raw.precedes_iff_transGen_child first second).mpr
      (by simpa only [firstReader, secondReader] using pairwise.rel_get_of_lt earlier))
  · exact (different (firstReader.symm.trans
      ((congrArg walk.atoms.get equal).trans secondReader))).elim
  · exact Or.inr ((raw.precedes_iff_transGen_child second first).mpr
      (by simpa only [firstReader, secondReader] using pairwise.rel_get_of_lt later))

private theorem time_lt_of_precedes {first second : (M).Atom} (before : (M).Precedes first second) :
    regular.strictPastCollisionWordAtomTime first < regular.strictPastCollisionWordAtomTime second := by
  change Relation.TransGen (M).Parent second first at before
  induction before using Relation.TransGen.trans_induction_on with
  | single parent => exact_mod_cast regular.strictPastCollisionWordAtomTime_lt_of_parent _ _ parent
  | trans _ _ left right => exact lt_trans right left

private theorem precedes_of_time_lt_on_line {first second : (M).Atom} {line : (M).Line}
    (firstOn : (M).AtomOnLine first line) (secondOn : (M).AtomOnLine second line)
    (before : regular.strictPastCollisionWordAtomTime first < regular.strictPastCollisionWordAtomTime second) :
    (M).Precedes first second := by
  have different : first ≠ second := fun equal => (lt_irrefl _) (equal ▸ before)
  rcases same_line_comparable (physicalCollisionWordRawIncidence_linePathWellFormed _)
    line first second firstOn secondOn different with ordered | reverse
  · exact ordered
  · exact (lt_asymm before (time_lt_of_precedes regular reverse)).elim

/-- True ambient event convexity follows from original molecular convexity. -/
theorem section15WordSelectedEvents_lineConvex (noTerminal : ¬ CollisionAt epsilon gamma query)
    (selected : Finset (M).Atom) (convex : AtomLineConvex M selected) :
    LineConvex actualTouches (regular.section15WordSelectedEvents selected) := by
  intro first middle last particle firstMem lastMem firstTouch middleTouch lastTouch
    firstBefore middleBefore
  obtain ⟨a, rfl⟩ := regular.section15WordAtomEvent_surjective noTerminal first
  obtain ⟨b, rfl⟩ := regular.section15WordAtomEvent_surjective noTerminal middle
  obtain ⟨c, rfl⟩ := regular.section15WordAtomEvent_surjective noTerminal last
  have firstOn := (regular.section15WordAtomEvent_touches_iff a particle).mp firstTouch
  have middleOn := (regular.section15WordAtomEvent_touches_iff b particle).mp middleTouch
  have lastOn := (regular.section15WordAtomEvent_touches_iff c particle).mp lastTouch
  apply (regular.section15WordAtomEvent_mem_selected selected b).mpr
  exact convex ((regular.section15WordAtomEvent_mem_selected selected a).mp firstMem)
    ((regular.section15WordAtomEvent_mem_selected selected c).mp lastMem) firstOn middleOn lastOn
    (precedes_of_time_lt_on_line regular firstOn middleOn firstBefore)
    (precedes_of_time_lt_on_line regular middleOn lastOn middleBefore)

/-- Exact participating physical labels, before taking any cardinality. -/
theorem section15WordSelectedEvents_participating_eq_image
    [Fintype (CollisionOccurrenceOn epsilon gamma query)] (selected : Finset (M).Atom) :
    participatingParticles actualTouches (regular.section15WordSelectedEvents selected) =
      ((M).section15ParticipatingLines selected).image regular.strictPastCollisionWordLineLabeling := by
  ext particle
  constructor
  · intro member
    obtain ⟨event, eventMem, touches⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨atom, atomMem, rfl⟩ := Finset.mem_image.mp eventMem
    exact Finset.mem_image.mpr ⟨regular.strictPastCollisionWordLineLabeling.symm particle,
      ((M).mem_section15ParticipatingLines selected _).mpr
        ⟨atom, atomMem, (regular.section15WordAtomEvent_touches_iff atom particle).mp touches⟩,
      regular.strictPastCollisionWordLineLabeling.apply_symm_apply particle⟩
  · intro member
    obtain ⟨line, lineMem, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨atom, atomMem, onLine⟩ := ((M).mem_section15ParticipatingLines selected line).mp lineMem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, regular.section15WordAtomEvent atom,
      (regular.section15WordAtomEvent_mem_selected selected atom).mpr atomMem, ?_⟩
    apply (regular.section15WordAtomEvent_touches_iff atom _).mpr
    simpa only [Equiv.symm_apply_apply] using onLine

end
end Boltzmann.HardSphere.RegularTrajectoryOn
