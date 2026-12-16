module

public import Boltzmann.Molecule.ActualRootedDescendantPartition
public import Boltzmann.Molecule.ActualRootClockDomain
public import Mathlib.Data.Finset.Pi
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Actual projected root-clock sections

Locked arXiv:2408.07818v3, printed91--92, equations(9.91)--(9.95).
The projected descendant domain is a literal coordinate image of the
original full-clock predicate. Every child projection below is witnessed
by the SAME full clock; no omitted clock is fixed in advance.

When the root is retained, its value caps every child projection. When
the root is omitted, the child projections are bounded by the original
upper endpoint, and the retained carrier contains only child blocks.
The latter carrier identity uses the existing actual descendant partition.
Its disjointness under unique-parent assumptions is a separate existing
fact, not a new premise in the pointwise image inclusions here.

The image is open, hence measurable, by the actual open coordinate map.
No image is identified with a marginal, and no projected-volume estimate
or root integration formula is asserted in this file.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProjectedRootClockSections

open Classical MeasureTheory
open ActualRootClockDomain ActualRootedDescendantPartition

noncomputable section

/-- Literal projection of the descendant clock constraints to the
retained original atom coordinates. -/
def projectedRootDomain
    (M : RawIncidence) (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ) :
    Set (↥(M.descendantsOf root \ omitted) → ℝ) :=
  (M.descendantsOf root \ omitted).restrict (π := fun _ : M.Atom => ℝ) ''
    rootClockDomain M root a b

/-- A child's retained coordinates are original retained root coordinates. -/
theorem childRetained_subset
    (M : RawIncidence) (omitted : Finset M.Atom) {root child : M.Atom}
    (childOfRoot : M.Parent root child) :
    M.descendantsOf child \ omitted ⊆ M.descendantsOf root \ omitted := by
  apply Finset.sdiff_subset_sdiff_left
  intro atom belowChild
  exact (M.mem_descendantsOf root atom).mpr
    (RawIncidence.IsDescendant.trans M
      ((M.mem_descendantsOf child atom).mp belowChild)
      (M.isDescendant_of_parent childOfRoot))

/-- The projection is open even if a retained block is empty. -/
theorem isOpen_projectedRootDomain
    (M : RawIncidence) (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ) :
    IsOpen (projectedRootDomain M root omitted a b) := by
  have openRestriction : IsOpenMap
      ((M.descendantsOf root \ omitted).restrict (π := fun _ : M.Atom => ℝ)) :=
    isOpenMap_fst.comp
      (Homeomorph.piEquivPiSubtypeProd
        (fun atom : M.Atom => atom ∈ M.descendantsOf root \ omitted)
        (fun _ : M.Atom => ℝ)).isOpenMap
  exact openRestriction _ (isOpen_rootClockDomain M root a b)

theorem measurableSet_projectedRootDomain
    (M : RawIncidence) (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ) :
    MeasurableSet (projectedRootDomain M root omitted a b) := by
  exact (isOpen_projectedRootDomain M root omitted a b).measurableSet

/-- Retaining the root gives a literal section inclusion: its retained
value lies in the original interval and is the upper cap for every child.
The child restriction is the existing finite-subset restriction map. -/
theorem projectedRootDomain_subset_retained_root
    (M : RawIncidence) (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ)
    (rootRetained : root ∉ omitted) :
    let rootCoordinate : ↥(M.descendantsOf root \ omitted) :=
      ⟨root, Finset.mem_sdiff.mpr ⟨M.self_mem_descendantsOf root, rootRetained⟩⟩
    projectedRootDomain M root omitted a b ⊆
      {retained | (a < retained rootCoordinate ∧ retained rootCoordinate < b) ∧
        ∀ child (childOfRoot : M.Parent root child),
          Finset.restrict₂ (π := fun _ : M.Atom => ℝ)
            (childRetained_subset M omitted childOfRoot) retained ∈
            projectedRootDomain M child omitted a (retained rootCoordinate)} := by
  dsimp only
  rintro retained ⟨times, member, equal⟩
  have split := (mem_rootClockDomain_iff_root_children M root a b times).mp member
  have rootRead : times root = retained
      ⟨root, Finset.mem_sdiff.mpr ⟨M.self_mem_descendantsOf root, rootRetained⟩⟩ :=
    congrFun equal ⟨root,
      Finset.mem_sdiff.mpr ⟨M.self_mem_descendantsOf root, rootRetained⟩⟩
  refine ⟨?_, ?_⟩
  · simpa only [← rootRead] using split.1
  · intro child childOfRoot
    refine ⟨times, ?_, ?_⟩
    · simpa only [← rootRead] using split.2 child childOfRoot
    · funext atom
      exact congrFun equal
        ⟨atom.1, childRetained_subset M omitted childOfRoot atom.2⟩

/-- The original-endpoint child inclusion used when the root is omitted.
It is valid even without omission; no root coordinate is integrated or
chosen by this statement. The carrier theorem below removes that coordinate
exactly in the omitted-root case. -/
theorem projectedRootDomain_subset_children
    (M : RawIncidence) (root : M.Atom) (omitted : Finset M.Atom) (a b : ℝ) :
    projectedRootDomain M root omitted a b ⊆
      {retained | ∀ child (childOfRoot : M.Parent root child),
        Finset.restrict₂ (π := fun _ : M.Atom => ℝ)
          (childRetained_subset M omitted childOfRoot) retained ∈
          projectedRootDomain M child omitted a b} := by
  rintro retained ⟨times, member, equal⟩ child childOfRoot
  have split := (mem_rootClockDomain_iff_root_children M root a b times).mp member
  have childMember := split.2 child childOfRoot
  refine ⟨times, ?_, ?_⟩
  · refine ⟨?_, childMember.2⟩
    intro atom belowChild
    exact ⟨(childMember.1 atom belowChild).1,
      (childMember.1 atom belowChild).2.trans split.1.2⟩
  · funext atom
    exact congrFun equal
      ⟨atom.1, childRetained_subset M omitted childOfRoot atom.2⟩

/-- If the root is omitted, the retained carrier has exactly the actual
retained child blocks and no root coordinate. No binary branching assumption
or choice of a value for an omitted clock is involved. -/
theorem retained_carrier_eq_children_of_root_omitted
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (root : M.Atom) (omitted : Finset M.Atom) (rootOmitted : root ∈ omitted) :
    M.descendantsOf root \ omitted =
      ((Finset.univ : Finset M.Atom).filter fun child => M.Parent root child).biUnion
        (fun child => M.descendantsOf child \ omitted) := by
  have eraseRoot : M.descendantsOf root \ omitted =
      (M.descendantsOf root).erase root \ omitted := by
    ext atom
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨member, notOmitted⟩
      refine ⟨⟨?_, member⟩, notOmitted⟩
      intro equal
      subst atom
      exact notOmitted rootOmitted
    · rintro ⟨⟨_, member⟩, notOmitted⟩
      exact ⟨member, notOmitted⟩
  rw [eraseRoot, descendants_erase_eq_children_biUnion M acyclic root]
  ext atom
  simp only [Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨child, childMember, member⟩, notOmitted⟩
    exact ⟨child, childMember, member, notOmitted⟩
  · rintro ⟨child, childMember, member, notOmitted⟩
    exact ⟨⟨child, childMember, member⟩, notOmitted⟩

end

end Boltzmann.Molecule.ActualProjectedRootClockSections
