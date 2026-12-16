module

public import Boltzmann.HardSphere.Definition514MarkedComponentFamilyRelabeling
public import Boltzmann.HardSphere.Definition514CanonicalEquation569Factorization
public import Boltzmann.HardSphere.Definition514MarkedNormalizedOrbitAverage

/-!
# Independent marked component choices for equation (5.61)

The right-hand side of equation (5.61) independently chooses a retained
marked class, one normalized single-root Definition-5.11 `T` class for every
discarded root, and an ordered allocation of the literal ambient nonroot
labels.  This module records that carrier without defining it as the image of
the canonical Definition-5.14 forward map.

The retained root set, its inclusion in the fixed ambient root set, the
marked retained quotient class, the complete discarded-root class family,
the displayed component order, its exact size vector, and the recursive
label allocation are all fields.  In particular, the actual allocation is
not replaced by its multinomial cardinality.

The generic carrier below is an unnormalized pre-carrier; its normalized
subtype imposes the literal paper interval on the ambient nonroot labels.

The final interface isolates the remaining inverse direction.  A genuine
inverse must assemble independently chosen representatives by iterated
Definition-5.7 disjoint union, transport the previous-label marking, prove
the exact regular-F clauses for the union, and prove that the canonical
Definition-5.14 decoder recovers every input block and class.  The available
disjoint-union interfaces do not yet assemble that entire dependent finite
family.  Consequently the inverse theorem
below is explicitly conditional on a named reconstruction certificate; it
does not identify the independent carrier with a forward-image quotient.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical
open Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-! ## Quotient-intrinsic component counts -/

/-- Particle-line count on the root-varying marked retained quotient. -/
def definition514AnyRootMarkedExactFClassParticleCount
    (parameters : Definition57Parameters) (ell : ℕ) :
    Definition514AnyRootMarkedExactFClass parameters ell → ℕ :=
  Quotient.lift
    (fun representative =>
      representative.marked.molecule.1.data.incidence.particleLineNumber)
    (by
      intro source target equivalent
      obtain ⟨iso⟩ := equivalent
      exact iso.moleculeIso.dataIso.particleLineNumber_eq.symm)

@[simp]
theorem definition514AnyRootMarkedExactFClassParticleCount_mk
    (representative : Definition514AnyRootMarkedExactF parameters ell) :
    definition514AnyRootMarkedExactFClassParticleCount parameters ell
        (definition514AnyRootMarkedExactFClass parameters ell representative) =
      representative.marked.molecule.1.data.incidence.particleLineNumber :=
  rfl

/-! ## Independent class choices -/

/-- Quotient-level Definition-5.14 eligibility of an independently selected
retained marked class.  The existential representative carries the literal
previous-label marking and satisfies the actual root-descent predicate; the
condition is not inferred merely from storing that marking. -/
def Definition514Equation561RetainedClassEligible
    (parameters : Definition57Parameters) (ell : ℕ)
    (retainedClass : Definition514AnyRootMarkedExactFClass parameters ell) :
    Prop :=
  ∃ representative : Definition514AnyRootMarkedExactF parameters ell,
    definition514AnyRootMarkedExactFClass parameters ell representative =
        retainedClass ∧
      Definition514RootDescendsIntoLabels
        representative.marked.molecule.1 representative.marked.previousLabels

/-- The quotient-level choices occurring on the right-hand side of (5.61).
No ambient marked class is stored and no coherence field asks these choices
to come from one. -/
structure Definition514Equation561IndependentClassChoice
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) where
  retainedRootLabels : Finset ℕ
  retainedRootLabels_subset : retainedRootLabels ⊆ Q
  retainedClass : Definition514AnyRootMarkedExactFClass parameters ell
  retainedClass_rootLabels :
    definition514AnyRootMarkedExactFClassRootLabels parameters ell
        retainedClass = retainedRootLabels
  retainedClass_eligible :
    Definition514Equation561RetainedClassEligible parameters ell retainedClass
  singleClasses :
    {root : ℕ // root ∈ Q \ retainedRootLabels} →
      Definition511T parameters ell

/-- Literal discarded-root labels of an independent class choice. -/
abbrev Definition514Equation561DiscardedRoot
    (choice : Definition514Equation561IndependentClassChoice
      parameters ell Q) :=
  {root : ℕ // root ∈ Q \ choice.retainedRootLabels}

/-- The component index has one retained slot and one slot for every
discarded literal root. -/
abbrev Definition514Equation561Component
    (choice : Definition514Equation561IndependentClassChoice
      parameters ell Q) :=
  Option (Definition514Equation561DiscardedRoot choice)

/-- Intrinsic nonroot count of each independently chosen quotient class. -/
def definition514Equation561ComponentNonrootCount
    (choice : Definition514Equation561IndependentClassChoice
      parameters ell Q) :
    Definition514Equation561Component choice → ℕ
  | none =>
      definition514AnyRootMarkedExactFClassParticleCount parameters ell
          choice.retainedClass - choice.retainedRootLabels.card
  | some root =>
      definition537Definition511FParticleCount (choice.singleClasses root) - 1

/-! ## The canonical forward point in the independent carrier -/

/-- Intrinsic discarded roots are identified with their literal labels in
the complement of the retained root set. -/
def definition514Equation561ForwardDiscardedRootEquiv
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514SingleRoot marked.molecule marked.previousLabels ≃
      {root : ℕ //
        root ∈ Q \ definition514CanonicalRetainedRootLabels marked} :=
  (definition514CanonicalSingleRootEquivLabelSet marked).trans
    { toFun := fun label => ⟨label.1, by
        rw [← canonicalSingleRootLabelSet_eq_sdiff marked]
        exact label.2⟩
      invFun := fun label => ⟨label.1, by
        rw [canonicalSingleRootLabelSet_eq_sdiff marked]
        exact label.2⟩
      left_inv := fun label => Subtype.ext rfl
      right_inv := fun label => Subtype.ext rfl }

@[simp]
theorem definition514Equation561ForwardDiscardedRootEquiv_apply_val
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    (definition514Equation561ForwardDiscardedRootEquiv marked root).1 =
      marked.molecule.1.labels root.1 :=
  rfl

/-- Independently typed retained and discarded class choices extracted from
one ambient marked representative.  The codomain itself contains no ambient
representative. -/
def definition514Equation561ForwardClassChoice
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514Equation561IndependentClassChoice parameters ell Q where
  retainedRootLabels := definition514CanonicalRetainedRootLabels marked
  retainedRootLabels_subset := by
    intro label hlabel
    have hunion : label ∈
        definition514CanonicalRetainedRootLabels marked ∪
          definition514CanonicalSingleRootLabelSet marked :=
      Finset.mem_union_left _ hlabel
    simpa only
      [definition514CanonicalRetainedRootLabels_union_singleRootLabels marked]
      using hunion
  retainedClass := definition514AnyRootMarkedExactFClass parameters ell
    (canonicalRetainedAnyRootMarkedExactF marked)
  retainedClass_rootLabels :=
    canonicalRetainedAnyRootMarkedExactFClass_rootLabels marked
  retainedClass_eligible := by
    refine ⟨canonicalRetainedAnyRootMarkedExactF marked, rfl, ?_⟩
    exact
      (definition514CanonicalRetainedMarkedExactFAtRoot_qualified
        marked).rootDescent
  singleClasses := fun root =>
    canonicalSingleClassByRootLabel marked ⟨root.1, by
      rw [canonicalSingleRootLabelSet_eq_sdiff marked]
      exact root.2⟩

@[simp]
theorem definition514Equation561ForwardClassChoice_retainedRootLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514Equation561ForwardClassChoice marked).retainedRootLabels =
      definition514CanonicalRetainedRootLabels marked :=
  rfl

@[simp]
theorem definition514Equation561ForwardClassChoice_retainedClass
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514Equation561ForwardClassChoice marked).retainedClass =
      definition514AnyRootMarkedExactFClass parameters ell
        (canonicalRetainedAnyRootMarkedExactF marked) :=
  rfl

@[simp]
theorem definition514Equation561ForwardClassChoice_singleClass
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    (definition514Equation561ForwardClassChoice marked).singleClasses
        (definition514Equation561ForwardDiscardedRootEquiv marked root) =
      definition514CanonicalSingleDefinition511TClass marked root := by
  unfold definition514Equation561ForwardClassChoice
  change canonicalSingleClassByRootLabel marked
      ((definition514CanonicalSingleRootEquivLabelSet marked) root) = _
  unfold canonicalSingleClassByRootLabel
  rw [Equiv.symm_apply_apply]

/-- Exact component-index bridge from the ambient decoder to the independent
literal-root carrier. -/
def definition514Equation561ForwardComponentEquiv
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Option (Definition514SingleRoot marked.molecule marked.previousLabels) ≃
      Definition514Equation561Component
        (definition514Equation561ForwardClassChoice marked) :=
  Equiv.optionCongr (definition514Equation561ForwardDiscardedRootEquiv marked)

@[simp]
theorem definition514Equation561ForwardComponentEquiv_none
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514Equation561ForwardComponentEquiv marked none = none :=
  rfl

@[simp]
theorem definition514Equation561ForwardComponentEquiv_some
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    definition514Equation561ForwardComponentEquiv marked (some root) =
      some (definition514Equation561ForwardDiscardedRootEquiv marked root) :=
  rfl

/-- Quotient-intrinsic independent component sizes agree pointwise with the
actual literal blocks decoded from the ambient representative. -/
theorem definition514Equation561ForwardComponentNonrootCount
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (part : Option
      (Definition514SingleRoot marked.molecule marked.previousLabels)) :
    definition514Equation561ComponentNonrootCount
        (definition514Equation561ForwardClassChoice marked)
        (definition514Equation561ForwardComponentEquiv marked part) =
      (definition514ActualComponentNonrootLabelSet marked.molecule
        marked.previousLabels part).card := by
  cases part with
  | none =>
      change
        definition514AnyRootMarkedExactFClassParticleCount parameters ell
            (definition514AnyRootMarkedExactFClass parameters ell
              (canonicalRetainedAnyRootMarkedExactF marked)) -
            (definition514CanonicalRetainedRootLabels marked).card = _
      rw [definition514AnyRootMarkedExactFClassParticleCount_mk]
      exact definition514CanonicalRetainedMarkedClass_nonrootCount marked
  | some root =>
      change
        definition537Definition511FParticleCount
            ((definition514Equation561ForwardClassChoice marked).singleClasses
              (definition514Equation561ForwardDiscardedRootEquiv marked root)) -
            1 = _
      rw [definition514Equation561ForwardClassChoice_singleClass]
      exact definition514CanonicalSingleDefinition511TClass_nonrootCount
        marked root

/-- Unnormalized independent right-hand-side pre-carrier before inverse
assembly.

`componentOrder` is explicit because the recursive implementation of an
allocation is ordered.  `componentOrder_toFinset` says that it displays each
retained/single component exactly once.  `allocationSizes_eq` is the exact
bridge between the implementation vector and the quotient-intrinsic class
counts. -/
structure Definition514Equation561IndependentRHS
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) where
  classChoice :
    Definition514Equation561IndependentClassChoice parameters ell Q
  ambientNonrootLabels : Finset ℕ
  ambientRootLabels_disjoint : Disjoint Q ambientNonrootLabels
  componentOrder : List (Definition514Equation561Component classChoice)
  componentOrder_nodup : componentOrder.Nodup
  componentOrder_toFinset : componentOrder.toFinset = Finset.univ
  allocationSizes : List ℕ
  allocationSizes_eq : allocationSizes = componentOrder.map
    (definition514Equation561ComponentNonrootCount classChoice)
  allocation : Proposition516OrderedLabelAllocation
    ambientNonrootLabels allocationSizes

/-! ### Canonical forward construction -/

/-- The canonical Definition-5.14 decoder lands in the genuinely independent
carrier.  Its component order is the ambient implementation order transported
through the explicit intrinsic-root/literal-root equivalence; it is not
silently replaced by the target subtype's own `Finset.toList` order. -/
def definition514Equation561ForwardRHS
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514Equation561IndependentRHS parameters ell Q where
  classChoice := definition514Equation561ForwardClassChoice marked
  ambientNonrootLabels :=
    marked.molecule.1.labels.nonrootLabelSet marked.molecule.1.data.layers
  ambientRootLabels_disjoint := by
    have hdisjoint := marked.molecule.1.labels.disjoint_rootLabelSet_nonrootLabelSet
      marked.molecule.1.data.layers
    rw [definition57ExactFAtRoot_rootLabelSet_eq marked.molecule] at hdisjoint
    exact hdisjoint
  componentOrder :=
    (Finset.univ : Finset (Option
      (Definition514SingleRoot marked.molecule marked.previousLabels))).toList.map
        (definition514Equation561ForwardComponentEquiv marked)
  componentOrder_nodup := by
    apply List.Nodup.map
      (definition514Equation561ForwardComponentEquiv marked).injective
    exact Finset.nodup_toList _
  componentOrder_toFinset := by
    ext targetPart
    constructor
    · intro _
      exact Finset.mem_univ targetPart
    · intro _
      let sourcePart :=
        (definition514Equation561ForwardComponentEquiv marked).symm targetPart
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr
        ⟨sourcePart, Finset.mem_toList.mpr (Finset.mem_univ sourcePart),
          (definition514Equation561ForwardComponentEquiv marked
            ).apply_symm_apply targetPart⟩
  allocationSizes :=
    ((Finset.univ : Finset (Option
      (Definition514SingleRoot marked.molecule marked.previousLabels))).toList.map
        (definition514ActualComponentNonrootLabelSet marked.molecule
          marked.previousLabels)).map Finset.card
  allocationSizes_eq := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro part _
    exact (definition514Equation561ForwardComponentNonrootCount marked part).symm
  allocation :=
    definition514CanonicalOrderedNonrootLabelAllocation marked.molecule
      marked.previousLabels

@[simp]
theorem definition514Equation561ForwardRHS_classChoice
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514Equation561ForwardRHS marked).classChoice =
      definition514Equation561ForwardClassChoice marked :=
  rfl

@[simp]
theorem definition514Equation561ForwardRHS_ambientNonrootLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514Equation561ForwardRHS marked).ambientNonrootLabels =
      marked.molecule.1.labels.nonrootLabelSet
        marked.molecule.1.data.layers :=
  rfl

@[simp]
theorem definition514Equation561ForwardRHS_allocation
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514Equation561ForwardRHS marked).allocation =
      definition514CanonicalOrderedNonrootLabelAllocation marked.molecule
        marked.previousLabels :=
  rfl

@[simp]
theorem definition514Equation561ForwardRHS_allocationBlocks
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514Equation561ForwardRHS marked).allocation.blocks =
      (Finset.univ : Finset (Option
        (Definition514SingleRoot marked.molecule
          marked.previousLabels))).toList.map
        (definition514ActualComponentNonrootLabelSet marked.molecule
          marked.previousLabels) :=
  definition514CanonicalOrderedNonrootLabelAllocation_blocks
    marked.molecule marked.previousLabels

namespace Definition514Equation561IndependentRHS

/-- Existence of a recursive ordered allocation forces the exact total-size
identity.  This converse direction is kept with the carrier because the
library's multinomial theorem takes the identity as an input. -/
private theorem orderedLabelAllocation_labels_card_eq_sum
    {Label : Type*} [DecidableEq Label] (labels : Finset Label) :
    ∀ {sizes : List ℕ},
      Proposition516OrderedLabelAllocation labels sizes →
        labels.card = sizes.sum := by
  intro sizes allocation
  induction sizes generalizing labels with
  | nil =>
      change ULift (PLift (labels = ∅)) at allocation
      rw [allocation.down.down]
      simp
  | cons size sizes ih =>
      rcases allocation with ⟨chosen, remaining⟩
      have hchosen := Finset.mem_powersetCard.mp chosen.2
      have hremaining := ih (labels := labels \ chosen.1) remaining
      rw [List.sum_cons]
      calc
        labels.card = (labels \ chosen.1).card + chosen.1.card :=
          (Finset.card_sdiff_add_card_eq_card hchosen.1).symm
        _ = sizes.sum + size := by rw [hremaining, hchosen.2]
        _ = size + sizes.sum := Nat.add_comm _ _

/-- Total nonroot particle count displayed by the independent component
family. -/
def totalNonrootCount
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) : ℕ :=
  rhs.allocationSizes.sum

/-- The allocation exhausts the literal ambient nonroot label carrier. -/
theorem allocation_blocks_union_eq
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    rhs.allocation.blocks.foldr (· ∪ ·) ∅ = rhs.ambientNonrootLabels :=
  rhs.allocation.blocks_union_eq

/-- The allocation blocks are pairwise disjoint as actual finite sets. -/
theorem allocation_blocks_pairwise_disjoint
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    rhs.allocation.blocks.Pairwise Disjoint :=
  rhs.allocation.blocks_pairwise_disjoint

/-- The exact block-cardinality vector is the intrinsic component-count
vector, not merely an equality of total cardinalities. -/
theorem allocation_blocks_card
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    rhs.allocation.blocks.map Finset.card = rhs.componentOrder.map
      (definition514Equation561ComponentNonrootCount rhs.classChoice) := by
  rw [rhs.allocation.blocks_card, rhs.allocationSizes_eq]

/-- The literal ambient nonroot label set has the exact sum of the displayed
component nonroot counts. -/
theorem ambientNonrootLabels_card
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    rhs.ambientNonrootLabels.card =
      (rhs.componentOrder.map
        (definition514Equation561ComponentNonrootCount
          rhs.classChoice)).sum := by
  rw [← rhs.allocationSizes_eq]
  exact orderedLabelAllocation_labels_card_eq_sum _ rhs.allocation

end Definition514Equation561IndependentRHS

/-- Exact arbitrary-root analogue of the normalized paper carrier
`(s,s+n]`: the literal ambient nonroot labels are the canonical interval
strictly above `Q`, with `n` equal to the displayed component total. -/
def Definition514Equation561CanonicalNonrootCarrier
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) : Prop :=
  rhs.ambientNonrootLabels =
    definition514CanonicalNonrootLabelSet Q rhs.totalNonrootCount

/-- The genuine normalized independent right-hand-side carrier for (5.61).
The underlying independent choices remain unrestricted; this subtype adds
exactly the paper label interval and no forward-image coherence field. -/
abbrev Definition514Equation561NormalizedIndependentRHS
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :=
  {rhs : Definition514Equation561IndependentRHS parameters ell Q //
    Definition514Equation561CanonicalNonrootCarrier rhs}

/-! ## Displayed representatives and literal allocation blocks -/

/-- The displayed component list gives an exact equivalence between a
component and its unique same-position list index. -/
noncomputable def definition514Equation561ComponentPositionEquiv
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    Definition514Equation561Component rhs.classChoice ≃
      Fin rhs.componentOrder.length :=
  (rhs.componentOrder_nodup.getEquivOfForallMemList rhs.componentOrder
    (fun part => by
      apply List.mem_toFinset.mp
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ part)).symm

@[simp]
theorem definition514Equation561ComponentPositionEquiv_get
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (part : Definition514Equation561Component rhs.classChoice) :
    rhs.componentOrder.get
        (definition514Equation561ComponentPositionEquiv rhs part) = part :=
  ((rhs.componentOrder_nodup.getEquivOfForallMemList rhs.componentOrder
    (fun target => by
      apply List.mem_toFinset.mp
      rw [rhs.componentOrder_toFinset]
      exact Finset.mem_univ target)).apply_symm_apply part)

@[simp]
theorem definition514Equation561ComponentPositionEquiv_orderGet
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (index : Fin rhs.componentOrder.length) :
    definition514Equation561ComponentPositionEquiv rhs
        (rhs.componentOrder.get index) = index := by
  let componentEquiv :=
    rhs.componentOrder_nodup.getEquivOfForallMemList rhs.componentOrder
      (fun target => by
        apply List.mem_toFinset.mp
        rw [rhs.componentOrder_toFinset]
        exact Finset.mem_univ target)
  change componentEquiv.symm (componentEquiv index) = index
  exact componentEquiv.symm_apply_apply index

/-- The recursive allocation has one literal block at every displayed
component position. -/
theorem definition514Equation561AllocationBlocks_length
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    rhs.allocation.blocks.length = rhs.componentOrder.length := by
  have hlength := congrArg List.length rhs.allocation_blocks_card
  simpa using hlength

/-- The allocation-list index corresponding to an independently displayed
component.  The cast is justified by the exact block-vector length theorem. -/
noncomputable def definition514Equation561ComponentBlockPosition
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (part : Definition514Equation561Component rhs.classChoice) :
    Fin rhs.allocation.blocks.length :=
  Fin.cast (definition514Equation561AllocationBlocks_length rhs).symm
    (definition514Equation561ComponentPositionEquiv rhs part)

/-- The actual allocation block at the component's unique displayed
position. -/
noncomputable def definition514Equation561IndependentComponentBlock
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (part : Definition514Equation561Component rhs.classChoice) : Finset ℕ :=
  rhs.allocation.blocks.get
    (definition514Equation561ComponentBlockPosition rhs part)

/-- Reading the independently indexed blocks in the displayed component
order recovers the recursive allocation's literal block list exactly. -/
theorem definition514Equation561AllocationBlocks_eq_componentMap
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    rhs.allocation.blocks = rhs.componentOrder.map
      (definition514Equation561IndependentComponentBlock rhs) := by
  apply List.ext_get (by
    simpa using definition514Equation561AllocationBlocks_length rhs)
  intro index hblocks hcomponents
  have horder : index < rhs.componentOrder.length := by
    simpa using hcomponents
  let position : Fin rhs.componentOrder.length := ⟨index, horder⟩
  calc
    rhs.allocation.blocks.get ⟨index, hblocks⟩ =
        definition514Equation561IndependentComponentBlock rhs
          (rhs.componentOrder.get position) := by
      unfold definition514Equation561IndependentComponentBlock
        definition514Equation561ComponentBlockPosition
      rw [definition514Equation561ComponentPositionEquiv_orderGet]
      congr
    _ = (rhs.componentOrder.map
          (definition514Equation561IndependentComponentBlock rhs)).get
            ⟨index, hcomponents⟩ := by
      simp [List.get_eq_getElem, position]

/-- Every independently indexed literal block has exactly the quotient-level
nonroot count of the component occupying the same displayed position. -/
theorem definition514Equation561IndependentComponentBlock_card
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561IndependentComponentBlock rhs part).card =
      definition514Equation561ComponentNonrootCount rhs.classChoice part := by
  have hcards := rhs.allocation_blocks_card
  rw [definition514Equation561AllocationBlocks_eq_componentMap,
    List.map_map] at hcards
  have hmem : part ∈ rhs.componentOrder := by
    apply List.mem_toFinset.mp
    rw [rhs.componentOrder_toFinset]
    exact Finset.mem_univ part
  simpa [Function.comp_apply] using
    (List.map_inj_left.mp hcards part hmem)

/-- Each independently indexed block is a literal subset of the ambient
nonroot-label carrier. -/
theorem definition514Equation561IndependentComponentBlock_subset
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (part : Definition514Equation561Component rhs.classChoice) :
    definition514Equation561IndependentComponentBlock rhs part ⊆
      rhs.ambientNonrootLabels := by
  apply rhs.allocation.block_subset_labels
  unfold definition514Equation561IndependentComponentBlock
  exact List.get_mem _ _

/-- Different independently indexed components receive disjoint literal
blocks, including the case where empty blocks occur more than once. -/
theorem definition514Equation561IndependentComponentBlock_disjoint
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    {first second : Definition514Equation561Component rhs.classChoice}
    (hne : first ≠ second) :
    Disjoint (definition514Equation561IndependentComponentBlock rhs first)
      (definition514Equation561IndependentComponentBlock rhs second) := by
  have hposition :
      definition514Equation561ComponentBlockPosition rhs first ≠
        definition514Equation561ComponentBlockPosition rhs second := by
    intro heq
    apply hne
    apply (definition514Equation561ComponentPositionEquiv rhs).injective
    apply Fin.ext
    simpa [definition514Equation561ComponentBlockPosition] using
      congrArg Fin.val heq
  rcases lt_or_gt_of_ne hposition with hlt | hgt
  · exact rhs.allocation_blocks_pairwise_disjoint.rel_get_of_lt hlt
  · exact
      (rhs.allocation_blocks_pairwise_disjoint.rel_get_of_lt hgt).symm

/-- Eligibility chooses an actual retained marked representative without
adding a reconstruction premise. -/
noncomputable def definition514Equation561ChosenRetainedRepresentative
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    Definition514AnyRootMarkedExactF parameters ell :=
  Classical.choose rhs.classChoice.retainedClass_eligible

theorem definition514Equation561ChosenRetainedRepresentative_class
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    definition514AnyRootMarkedExactFClass parameters ell
        (definition514Equation561ChosenRetainedRepresentative rhs) =
      rhs.classChoice.retainedClass :=
  (Classical.choose_spec rhs.classChoice.retainedClass_eligible).1

theorem definition514Equation561ChosenRetainedRepresentative_qualified
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    Definition514RootDescendsIntoLabels
      (definition514Equation561ChosenRetainedRepresentative rhs).marked.molecule.1
      (definition514Equation561ChosenRetainedRepresentative rhs).marked.previousLabels :=
  (Classical.choose_spec rhs.classChoice.retainedClass_eligible).2

theorem definition514Equation561ChosenRetainedRepresentative_rootLabels
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    (definition514Equation561ChosenRetainedRepresentative rhs).rootLabels =
      rhs.classChoice.retainedRootLabels := by
  calc
    (definition514Equation561ChosenRetainedRepresentative rhs).rootLabels =
        definition514AnyRootMarkedExactFClassRootLabels parameters ell
          (definition514AnyRootMarkedExactFClass parameters ell
            (definition514Equation561ChosenRetainedRepresentative rhs)) := rfl
    _ = definition514AnyRootMarkedExactFClassRootLabels parameters ell
          rhs.classChoice.retainedClass := by
      rw [definition514Equation561ChosenRetainedRepresentative_class]
    _ = rhs.classChoice.retainedRootLabels :=
      rhs.classChoice.retainedClass_rootLabels

/-- Canonical representative selected from each independently chosen
normalized one-root quotient class. -/
noncomputable def definition514Equation561ChosenSingleRepresentative
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    Definition57ExactF parameters ell 1 :=
  Quotient.out (rhs.classChoice.singleClasses root)

theorem definition514Equation561ChosenSingleRepresentative_class
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    definition511FClass parameters ell 1
        (definition514Equation561ChosenSingleRepresentative rhs root) =
      rhs.classChoice.singleClasses root :=
  Quotient.out_eq _

/-- Exact cardinality bridge from the retained representative's actual
nonroot-label carrier to its same-position allocation block. -/
theorem definition514Equation561ChosenRetainedNonrootLabel_card
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    ((definition514Equation561ChosenRetainedRepresentative rhs
      ).marked.molecule.1.labels.nonrootLabelSet
        (definition514Equation561ChosenRetainedRepresentative rhs
          ).marked.molecule.1.data.layers).card =
      (definition514Equation561IndependentComponentBlock rhs none).card := by
  rw [definition514Equation561IndependentComponentBlock_card,
    LineLabeling.card_nonrootLabelSet]
  unfold definition514Equation561ComponentNonrootCount
  rw [← definition514Equation561ChosenRetainedRepresentative_rootLabels rhs,
    ← definition514Equation561ChosenRetainedRepresentative_class rhs,
    definition514AnyRootMarkedExactFClassParticleCount_mk]
  exact definition514ExactFAtRoot_nonrootLineNumber_eq_particle_sub_rootCard
    (definition514Equation561ChosenRetainedRepresentative rhs).marked.molecule

/-- Actual retained nonroot labels and their independently allocated literal
block are equivalent finite carriers, not merely equicardinal numbers. -/
noncomputable def definition514Equation561ChosenRetainedNonrootLabelEquiv
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    {label : ℕ // label ∈
      (definition514Equation561ChosenRetainedRepresentative rhs
        ).marked.molecule.1.labels.nonrootLabelSet
          (definition514Equation561ChosenRetainedRepresentative rhs
            ).marked.molecule.1.data.layers} ≃
      {label : ℕ // label ∈
        definition514Equation561IndependentComponentBlock rhs none} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact definition514Equation561ChosenRetainedNonrootLabel_card rhs)

/-- Exact cardinality bridge from a chosen normalized single-root
representative's actual nonroot labels to its same-position block. -/
theorem definition514Equation561ChosenSingleNonrootLabel_card
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    ((definition514Equation561ChosenSingleRepresentative rhs root
      ).1.labels.nonrootLabelSet
        (definition514Equation561ChosenSingleRepresentative rhs root
          ).1.data.layers).card =
      (definition514Equation561IndependentComponentBlock rhs
        (some root)).card := by
  rw [definition514Equation561IndependentComponentBlock_card,
    LineLabeling.card_nonrootLabelSet]
  unfold definition514Equation561ComponentNonrootCount
  change
    (definition514Equation561ChosenSingleRepresentative rhs root
      ).1.data.layers.nonrootLineNumber =
      definition537Definition511FParticleCount
        (rhs.classChoice.singleClasses root) - 1
  rw [← definition514Equation561ChosenSingleRepresentative_class rhs root,
    definition537Definition511FParticleCount_mk]
  exact nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
    (definition514Equation561ChosenSingleRepresentative rhs root).1 1
    (definition514Equation561ChosenSingleRepresentative rhs root).2.1.2.2.1

/-- Actual normalized one-root nonroot labels and their independently
allocated literal block are explicitly equivalent finite carriers. -/
noncomputable def definition514Equation561ChosenSingleNonrootLabelEquiv
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    {label : ℕ // label ∈
      (definition514Equation561ChosenSingleRepresentative rhs root
        ).1.labels.nonrootLabelSet
          (definition514Equation561ChosenSingleRepresentative rhs root
            ).1.data.layers} ≃
      {label : ℕ // label ∈
        definition514Equation561IndependentComponentBlock rhs (some root)} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact definition514Equation561ChosenSingleNonrootLabel_card rhs root)

/-- A simultaneous representative-level realization of every independently
chosen quotient class and every literal allocation block.

The single representatives remain normalized with root set `{1}`, exactly
as in Definition 5.11.  The explicit nonroot-label equivalences are the
required bridge to the ambient blocks; they are not replaced by equal
cardinalities.  Relabeling their roots from `1` to the displayed literal
discarded roots is part of the subsequent reconstruction certificate. -/
structure Definition514Equation561IndependentRHSRealization
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) where
  retainedRepresentative : Definition514AnyRootMarkedExactF parameters ell
  retainedRootLabels_eq : retainedRepresentative.rootLabels =
    rhs.classChoice.retainedRootLabels
  retainedClass_eq :
    definition514AnyRootMarkedExactFClass parameters ell
        retainedRepresentative = rhs.classChoice.retainedClass
  retainedQualified : Definition514RootDescendsIntoLabels
    retainedRepresentative.marked.molecule.1
      retainedRepresentative.marked.previousLabels
  singleRepresentatives :
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) →
      Definition57ExactF parameters ell 1
  singleClass_eq : ∀ root,
    definition511FClass parameters ell 1 (singleRepresentatives root) =
      rhs.classChoice.singleClasses root
  componentBlocks :
    Definition514Equation561Component rhs.classChoice → Finset ℕ
  allocation_blocks : rhs.allocation.blocks =
    rhs.componentOrder.map componentBlocks
  componentBlocks_subset : ∀ part,
    componentBlocks part ⊆ rhs.ambientNonrootLabels
  componentBlocks_disjoint : ∀ {first second}, first ≠ second →
    Disjoint (componentBlocks first) (componentBlocks second)
  retainedNonrootLabelEquiv :
    {label : ℕ // label ∈
      retainedRepresentative.marked.molecule.1.labels.nonrootLabelSet
        retainedRepresentative.marked.molecule.1.data.layers} ≃
      {label : ℕ // label ∈ componentBlocks none}
  singleNonrootLabelEquiv : ∀ root,
    {label : ℕ // label ∈
      (singleRepresentatives root).1.labels.nonrootLabelSet
        (singleRepresentatives root).1.data.layers} ≃
      {label : ℕ // label ∈ componentBlocks (some root)}

namespace Definition514Equation561IndependentRHSRealization

/-- The literal previous-label marking carried by the retained marked
representative.  This accessor prevents that dependency from being hidden
inside the quotient field. -/
def retainedPreviousLabels
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Finset ℕ :=
  realization.retainedRepresentative.marked.previousLabels

/-- Every retained previous label is a genuine particle label of the
displayed retained representative. -/
theorem retainedPreviousLabels_subset
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    realization.retainedPreviousLabels ⊆
      realization.retainedRepresentative.marked.molecule.1.labels.labelSet :=
  realization.retainedRepresentative.marked.previousLabels_subset

/-- The retained block cardinality is the quotient-intrinsic retained
nonroot count. -/
theorem retainedBlock_card
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (realization.componentBlocks none).card =
      definition514Equation561ComponentNonrootCount rhs.classChoice none := by
  rw [← Fintype.card_coe]
  rw [← Fintype.card_congr realization.retainedNonrootLabelEquiv]
  rw [Fintype.card_coe,
    LineLabeling.card_nonrootLabelSet]
  unfold definition514Equation561ComponentNonrootCount
  rw [← realization.retainedRootLabels_eq,
    ← realization.retainedClass_eq,
    definition514AnyRootMarkedExactFClassParticleCount_mk]
  exact definition514ExactFAtRoot_nonrootLineNumber_eq_particle_sub_rootCard
    realization.retainedRepresentative.marked.molecule

/-- Every single block cardinality is the intrinsic nonroot count of its
chosen normalized Definition-5.11 class. -/
theorem singleBlock_card
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    (realization.componentBlocks (some root)).card =
      definition514Equation561ComponentNonrootCount rhs.classChoice
        (some root) := by
  rw [← Fintype.card_coe]
  rw [← Fintype.card_congr (realization.singleNonrootLabelEquiv root)]
  rw [Fintype.card_coe, LineLabeling.card_nonrootLabelSet]
  unfold definition514Equation561ComponentNonrootCount
  change
    (realization.singleRepresentatives root).1.data.layers.nonrootLineNumber =
      definition537Definition511FParticleCount
        (rhs.classChoice.singleClasses root) - 1
  rw [← realization.singleClass_eq root,
    definition537Definition511FParticleCount_mk]
  have hcount :=
    nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
      (realization.singleRepresentatives root).1 1
      (realization.singleRepresentatives root).2.1.2.2.1
  simpa using hcount

end Definition514Equation561IndependentRHSRealization

/-- Every independent unnormalized pre-carrier point has a simultaneous
representative-level realization.  The representatives come from the
eligibility witness and `Quotient.out`; blocks are read at their exact
positions in `componentOrder`, and the label equivalences are genuine
finite-carrier equivalences supplied by the proved block-card identities. -/
noncomputable def definition514Equation561IndependentRHSRealizationOf
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    Definition514Equation561IndependentRHSRealization rhs where
  retainedRepresentative :=
    definition514Equation561ChosenRetainedRepresentative rhs
  retainedRootLabels_eq :=
    definition514Equation561ChosenRetainedRepresentative_rootLabels rhs
  retainedClass_eq :=
    definition514Equation561ChosenRetainedRepresentative_class rhs
  retainedQualified :=
    definition514Equation561ChosenRetainedRepresentative_qualified rhs
  singleRepresentatives :=
    definition514Equation561ChosenSingleRepresentative rhs
  singleClass_eq :=
    definition514Equation561ChosenSingleRepresentative_class rhs
  componentBlocks := definition514Equation561IndependentComponentBlock rhs
  allocation_blocks :=
    definition514Equation561AllocationBlocks_eq_componentMap rhs
  componentBlocks_subset :=
    definition514Equation561IndependentComponentBlock_subset rhs
  componentBlocks_disjoint := by
    intro first second hne
    exact definition514Equation561IndependentComponentBlock_disjoint rhs hne
  retainedNonrootLabelEquiv :=
    definition514Equation561ChosenRetainedNonrootLabelEquiv rhs
  singleNonrootLabelEquiv :=
    definition514Equation561ChosenSingleNonrootLabelEquiv rhs

/-- Unconditional inhabitance of the exact realization carrier for every
independent RHS choice. -/
theorem definition514Equation561IndependentRHSRealization_nonempty
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    Nonempty (Definition514Equation561IndependentRHSRealization rhs) :=
  ⟨definition514Equation561IndependentRHSRealizationOf rhs⟩

/-! ## Any-root retained normalization into the equation-(5.69) carrier -/

/-- The literal permutation sending an arbitrary retained root finset to the
paper interval `[1, |roots|]`. -/
noncomputable def definition514Equation561AnyRootRetainedNormalizationPermutation
    (representative : Definition514AnyRootMarkedExactF parameters ell) :
    Equiv.Perm ℕ :=
  definition514RootSetNormalizationPermutation representative.rootLabels

/-- The previous-label carrier is transported by the very same root-label
normalization permutation as the retained molecule. -/
noncomputable def definition514Equation561AnyRootNormalizedPreviousLabels
    (representative : Definition514AnyRootMarkedExactF parameters ell) :
    Finset ℕ :=
  representative.marked.previousLabels.image
    (definition514Equation561AnyRootRetainedNormalizationPermutation
      representative)

/-- Explicit equivalence between the retained representative's literal
previous labels and their normalized image. -/
noncomputable def definition514Equation561AnyRootNormalizedPreviousLabelEquiv
    (representative : Definition514AnyRootMarkedExactF parameters ell) :
    {label : ℕ // label ∈ representative.marked.previousLabels} ≃
      {label : ℕ // label ∈
        definition514Equation561AnyRootNormalizedPreviousLabels
          representative} :=
  definition514FinsetImageEquiv representative.marked.previousLabels
    (definition514Equation561AnyRootRetainedNormalizationPermutation
      representative)

/-- The whole retained molecule after literal simultaneous label
normalization.  No second component restriction is performed. -/
noncomputable def definition514Equation561AnyRootNormalizedRetainedMolecule
    (representative : Definition514AnyRootMarkedExactF parameters ell) :
    LabeledMolecule :=
  representative.marked.molecule.1.postcomposeLabels
    (definition514Equation561AnyRootRetainedNormalizationPermutation
      representative)

/-- The normalized whole retained molecule has exactly the Definition-5.11
root interval. -/
theorem definition514Equation561AnyRootNormalizedRetainedMolecule_rootLabelSet
    (representative : Definition514AnyRootMarkedExactF parameters ell) :
    (definition514Equation561AnyRootNormalizedRetainedMolecule
      representative).labels.rootLabelSet
        (definition514Equation561AnyRootNormalizedRetainedMolecule
          representative).data.layers =
      Finset.Icc 1 representative.rootLabels.card := by
  rw [definition514Equation561AnyRootNormalizedRetainedMolecule,
    LabeledMolecule.postcomposeLabels_rootLabelSet,
    definition57ExactFAtRoot_rootLabelSet_eq]
  exact definition514RootSetNormalizationPermutation_image
    representative.rootLabels

/-- Exact Definition-5.7 regularity transported through the literal
root-normalization permutation. -/
theorem definition514Equation561AnyRootNormalizedRetained_exactIsFRepresentative
    (representative : Definition514AnyRootMarkedExactF parameters ell) :
    Definition57ExactIsFRepresentative parameters ell
      representative.rootLabels.card
      (definition514Equation561AnyRootNormalizedRetainedMolecule
        representative) := by
  have hmapped := representative.marked.molecule.2.postcomposeLabels
    (definition514Equation561AnyRootRetainedNormalizationPermutation
      representative)
  have hrootImage := definition514RootSetNormalizationPermutation_image
    representative.rootLabels
  unfold definition514Equation561AnyRootRetainedNormalizationPermutation at hmapped
  rw [hrootImage] at hmapped
  exact (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell
    representative.rootLabels.card
    (definition514Equation561AnyRootNormalizedRetainedMolecule
      representative)).mp hmapped

/-- Exact Definition-5.11 representative obtained by normalizing the whole
eligible retained representative. -/
noncomputable def definition514Equation561AnyRootNormalizedRetainedExactF
    (representative : Definition514AnyRootMarkedExactF parameters ell) :
    Definition57ExactF parameters ell representative.rootLabels.card :=
  ⟨definition514Equation561AnyRootNormalizedRetainedMolecule representative,
    definition514Equation561AnyRootNormalizedRetained_exactIsFRepresentative
      representative⟩

/-- Root descent is transported by the same literal permutation and image;
this is the predicate-level bridge, not an inference from cardinality. -/
theorem definition514Equation561AnyRootNormalizedRetained_rootDescends
    (representative : Definition514AnyRootMarkedExactF parameters ell)
    (qualified : Definition514RootDescendsIntoLabels
      representative.marked.molecule.1
        representative.marked.previousLabels) :
    Definition514RootDescendsIntoLabels
      (definition514Equation561AnyRootNormalizedRetainedMolecule
        representative)
      (definition514Equation561AnyRootNormalizedPreviousLabels
        representative) := by
  exact (definition514RootDescendsIntoLabels_postcomposeLabels_image_iff
    representative.marked.molecule.1 representative.marked.previousLabels
    (definition514Equation561AnyRootRetainedNormalizationPermutation
      representative)).mpr qualified

/-- Coarse Definition-5.11 class of the normalized whole retained
representative. -/
noncomputable def definition514Equation561AnyRootNormalizedRetainedClass
    (representative : Definition514AnyRootMarkedExactF parameters ell) :
    Definition511F parameters ell representative.rootLabels.card :=
  definition511FClass parameters ell representative.rootLabels.card
    (definition514Equation561AnyRootNormalizedRetainedExactF representative)

/-- A qualified arbitrary-root marked retained representative lands in the
exact normalized eligible Definition-5.11 subtype. -/
noncomputable def definition514Equation561AnyRootNormalizedEligibleRetainedClass
    (representative : Definition514AnyRootMarkedExactF parameters ell)
    (qualified : Definition514RootDescendsIntoLabels
      representative.marked.molecule.1
        representative.marked.previousLabels) :
    Definition514Equation569EligibleRetainedClass parameters ell
      representative.rootLabels.card
      (definition514Equation561AnyRootNormalizedPreviousLabels
        representative) :=
  ⟨definition514Equation561AnyRootNormalizedRetainedClass representative,
    ⟨definition514Equation561AnyRootNormalizedRetainedExactF representative,
      rfl,
      definition514Equation561AnyRootNormalizedRetained_rootDescends
        representative qualified⟩⟩

/-- Quotient-level domain of eligible arbitrary-root marked retained
classes. -/
abbrev Definition514Equation561EligibleAnyRootRetainedClass
    (parameters : Definition57Parameters) (ell : ℕ) :=
  {retainedClass : Definition514AnyRootMarkedExactFClass parameters ell //
    Definition514Equation561RetainedClassEligible parameters ell
      retainedClass}

/-- Exact class-to-normalized-eligibility data.  It deliberately records a
representative and the literal previous-label equivalence: the target
eligibility subtype depends on that normalized literal finset.

This is a map package rather than an `Equiv`.  The coarse Definition-5.11
quotient does not retain the source's arbitrary literal root carrier or its
pre-normalization previous-label values, so those data cannot be recovered
from the target class alone. -/
structure Definition514Equation561AnyRootRetainedClassNormalizationBridge
    (retainedClass : Definition514AnyRootMarkedExactFClass parameters ell) where
  representative : Definition514AnyRootMarkedExactF parameters ell
  retainedClass_eq :
    definition514AnyRootMarkedExactFClass parameters ell representative =
      retainedClass
  retainedRootLabels_eq : representative.rootLabels =
    definition514AnyRootMarkedExactFClassRootLabels parameters ell retainedClass
  qualified : Definition514RootDescendsIntoLabels
    representative.marked.molecule.1 representative.marked.previousLabels
  normalizedPreviousLabels : Finset ℕ
  normalizedPreviousLabels_eq : normalizedPreviousLabels =
    definition514Equation561AnyRootNormalizedPreviousLabels representative
  previousLabelEquiv :
    {label : ℕ // label ∈ representative.marked.previousLabels} ≃
      {label : ℕ // label ∈ normalizedPreviousLabels}
  normalizedEligibleClass :
    Definition514Equation569EligibleRetainedClass parameters ell
      representative.rootLabels.card normalizedPreviousLabels
  normalizedEligibleClass_eq : normalizedEligibleClass.1 =
    definition514Equation561AnyRootNormalizedRetainedClass representative

/-- Build the exact normalization package from any displayed eligible
representative of an arbitrary-root marked quotient class. -/
noncomputable def
    definition514Equation561AnyRootRetainedClassNormalizationBridgeOfRepresentative
    (retainedClass : Definition514AnyRootMarkedExactFClass parameters ell)
    (representative : Definition514AnyRootMarkedExactF parameters ell)
    (hclass : definition514AnyRootMarkedExactFClass parameters ell
      representative = retainedClass)
    (qualified : Definition514RootDescendsIntoLabels
      representative.marked.molecule.1
        representative.marked.previousLabels) :
    Definition514Equation561AnyRootRetainedClassNormalizationBridge
      retainedClass where
  representative := representative
  retainedClass_eq := hclass
  retainedRootLabels_eq := by
    rw [← hclass]
    rfl
  qualified := qualified
  normalizedPreviousLabels :=
    definition514Equation561AnyRootNormalizedPreviousLabels representative
  normalizedPreviousLabels_eq := rfl
  previousLabelEquiv :=
    definition514Equation561AnyRootNormalizedPreviousLabelEquiv representative
  normalizedEligibleClass :=
    definition514Equation561AnyRootNormalizedEligibleRetainedClass
      representative qualified
  normalizedEligibleClass_eq := rfl

/-- Explicit choice function from every eligible arbitrary-root marked
retained class to its exact normalized eligibility package. -/
noncomputable def definition514Equation561NormalizeEligibleAnyRootRetainedClass
    (retained :
      Definition514Equation561EligibleAnyRootRetainedClass parameters ell) :
    Definition514Equation561AnyRootRetainedClassNormalizationBridge
      retained.1 :=
  definition514Equation561AnyRootRetainedClassNormalizationBridgeOfRepresentative
    retained.1 (Classical.choose retained.2)
    (Classical.choose_spec retained.2).1
    (Classical.choose_spec retained.2).2

/-! ### Compatibility with the canonical Definition-5.14 forward case -/

@[simp]
theorem definition514Equation561CanonicalRetained_normalizedPreviousLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514Equation561AnyRootNormalizedPreviousLabels
        (canonicalRetainedAnyRootMarkedExactF marked) =
      definition514Equation569NormalizedPreviousLabels marked.molecule
        marked.previousLabels :=
  rfl

/-- The explicit previous-label equivalence in the arbitrary-root bridge is
literally the production carrier equivalence on the canonical retained
residual. -/
theorem definition514Equation561CanonicalRetained_previousLabelEquiv
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514Equation561AnyRootNormalizedPreviousLabelEquiv
        (canonicalRetainedAnyRootMarkedExactF marked) =
      definition514Equation569NormalizedPreviousLabelEquiv marked.molecule
        marked.previousLabels :=
  rfl

@[simp]
theorem definition514Equation561CanonicalRetained_normalizedMolecule
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514Equation561AnyRootNormalizedRetainedMolecule
        (canonicalRetainedAnyRootMarkedExactF marked) =
      definition514Equation569NormalizedRetainedMolecule marked.molecule
        marked.previousLabels :=
  rfl

@[simp]
theorem definition514Equation561CanonicalRetained_normalizedClass
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514Equation561AnyRootNormalizedRetainedClass
        (canonicalRetainedAnyRootMarkedExactF marked) =
      definition514Equation569NormalizedRetainedClass marked.molecule
        marked.previousLabels :=
  rfl

/-- The canonical forward retained class and the existing production
normalized eligible retained class agree on the actual Definition-5.11
quotient value, while the first conjunct records compatibility with the
independent RHS class choice. -/
theorem definition514Equation561CanonicalForward_retainedNormalization_compatible
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514AnyRootMarkedExactFClass parameters ell
        (canonicalRetainedAnyRootMarkedExactF marked) =
      (definition514Equation561ForwardClassChoice marked).retainedClass ∧
    (definition514Equation561AnyRootNormalizedEligibleRetainedClass
      (canonicalRetainedAnyRootMarkedExactF marked)
      (definition514CanonicalRetainedMarkedExactFAtRoot_qualified
        marked).rootDescent).1 =
      (definition514CanonicalMarkedEquation569EligibleRetainedClass marked).1 :=
  ⟨rfl, rfl⟩

/-! ### Canonical forward realization -/

/-- Read the actual ambient block belonging to an independently indexed
forward component by the explicit component-index equivalence. -/
def definition514Equation561ForwardComponentBlock
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514Equation561Component
        (definition514Equation561ForwardClassChoice marked) → Finset ℕ :=
  fun part => definition514ActualComponentNonrootLabelSet marked.molecule
    marked.previousLabels
    ((definition514Equation561ForwardComponentEquiv marked).symm part)

@[simp]
theorem definition514Equation561ForwardComponentBlock_apply
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (part : Option
      (Definition514SingleRoot marked.molecule marked.previousLabels)) :
    definition514Equation561ForwardComponentBlock marked
        (definition514Equation561ForwardComponentEquiv marked part) =
      definition514ActualComponentNonrootLabelSet marked.molecule
        marked.previousLabels part := by
  simp [definition514Equation561ForwardComponentBlock]

/-- The canonical forward point has a complete displayed realization inside
the independent carrier.  In the single-root slots the exact bridge from
normalized Definition-5.11 labels to inherited ambient block labels is the
inverse of the line-mediated ambient-label equivalence. -/
def definition514Equation561ForwardRHSRealization
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514Equation561IndependentRHSRealization
      (definition514Equation561ForwardRHS marked) where
  retainedRepresentative := canonicalRetainedAnyRootMarkedExactF marked
  retainedRootLabels_eq := rfl
  retainedClass_eq := rfl
  retainedQualified :=
    (definition514CanonicalRetainedMarkedExactFAtRoot_qualified
      marked).rootDescent
  singleRepresentatives := fun root =>
    definition514NormalizedSingleComponentExactT marked.molecule
      marked.previousLabels
      ((definition514Equation561ForwardDiscardedRootEquiv marked).symm root)
  singleClass_eq := by
    intro root
    let sourceRoot :=
      (definition514Equation561ForwardDiscardedRootEquiv marked).symm root
    have hclass :=
      definition514Equation561ForwardClassChoice_singleClass marked sourceRoot
    have hroot :
        definition514Equation561ForwardDiscardedRootEquiv marked sourceRoot =
          root :=
      (definition514Equation561ForwardDiscardedRootEquiv marked).apply_symm_apply
        root
    rw [hroot] at hclass
    exact hclass.symm
  componentBlocks := definition514Equation561ForwardComponentBlock marked
  allocation_blocks := by
    change
      (definition514CanonicalOrderedNonrootLabelAllocation marked.molecule
        marked.previousLabels).blocks =
        ((Finset.univ : Finset (Option
          (Definition514SingleRoot marked.molecule
            marked.previousLabels))).toList.map
          (definition514Equation561ForwardComponentEquiv marked)).map
            (definition514Equation561ForwardComponentBlock marked)
    rw [definition514CanonicalOrderedNonrootLabelAllocation_blocks,
      List.map_map]
    apply List.map_congr_left
    intro part _
    exact (definition514Equation561ForwardComponentBlock_apply marked part).symm
  componentBlocks_subset := by
    intro part
    exact definition514ActualComponentNonrootLabelSet_subset marked.molecule
      marked.previousLabels
      ((definition514Equation561ForwardComponentEquiv marked).symm part)
  componentBlocks_disjoint := by
    intro first second hne
    apply definition514ActualComponentNonrootLabelSet_disjoint marked.molecule
      marked.previousLabels
    intro heq
    apply hne
    exact (definition514Equation561ForwardComponentEquiv marked).symm.injective
      heq
  retainedNonrootLabelEquiv := Equiv.refl _
  singleNonrootLabelEquiv := by
    intro root
    let sourceRoot :=
      (definition514Equation561ForwardDiscardedRootEquiv marked).symm root
    change
      {label : ℕ // label ∈
        (definition514NormalizedSingleComponent marked.molecule
          marked.previousLabels sourceRoot).labels.nonrootLabelSet
            (definition514NormalizedSingleComponent marked.molecule
              marked.previousLabels sourceRoot).data.layers} ≃
        {label : ℕ // label ∈
          definition514ActualComponentNonrootLabelSet marked.molecule
            marked.previousLabels (some sourceRoot)}
    exact (definition514CanonicalSingleAmbientLabelEquivNormalized
      marked sourceRoot).symm

@[simp]
theorem definition514Equation561ForwardRHSRealization_previousLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514Equation561ForwardRHSRealization marked
      ).retainedPreviousLabels = marked.previousLabels :=
  rfl

@[simp]
theorem definition514Equation561ForwardRHSRealization_componentBlock
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (part : Option
      (Definition514SingleRoot marked.molecule marked.previousLabels)) :
    (definition514Equation561ForwardRHSRealization marked).componentBlocks
        (definition514Equation561ForwardComponentEquiv marked part) =
      definition514ActualComponentNonrootLabelSet marked.molecule
        marked.previousLabels part :=
  definition514Equation561ForwardComponentBlock_apply marked part

/-! ## Exact paper normalization of the forward label carrier -/

/-- After arbitrary-root normalization, the independent
carrier's ambient nonroot labels are literally the canonical interval above
the fixed root set `Q`. -/
theorem definition514Equation561ForwardRHS_QNormalized_nonrootLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514Equation561ForwardRHS
      (definition514QNormalizedMarkedExactFAtRoot marked)
      ).ambientNonrootLabels =
      definition514CanonicalNonrootLabelSet Q
        marked.molecule.1.data.layers.nonrootLineNumber := by
  change
    (definition514QNormalizedLabeledMolecule marked).labels.nonrootLabelSet
        (definition514QNormalizedLabeledMolecule marked).data.layers = _
  exact definition514QNormalizedLabeledMolecule_nonrootLabelSet marked

/-- The component total of the normalized forward point is exactly the
ambient molecule's nonroot-line number.  This uses the literal allocation
cardinality identity, not an identification of component carriers. -/
theorem definition514Equation561ForwardRHS_QNormalized_totalNonrootCount
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514Equation561ForwardRHS
      (definition514QNormalizedMarkedExactFAtRoot marked)
      ).totalNonrootCount =
        marked.molecule.1.data.layers.nonrootLineNumber := by
  let normalized := definition514QNormalizedMarkedExactFAtRoot marked
  let rhs := definition514Equation561ForwardRHS normalized
  have hcard := rhs.ambientNonrootLabels_card
  have hlabels :=
    definition514Equation561ForwardRHS_QNormalized_nonrootLabels marked
  change rhs.totalNonrootCount =
    marked.molecule.1.data.layers.nonrootLineNumber
  unfold Definition514Equation561IndependentRHS.totalNonrootCount
  rw [rhs.allocationSizes_eq]
  rw [hlabels, definition514CanonicalNonrootLabelSet_card] at hcard
  exact hcard.symm

/-- The arbitrary-root normalized forward representative lands in the exact
normalized independent RHS subtype. -/
def definition514Equation561ForwardNormalizedIndependentRHS
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514Equation561NormalizedIndependentRHS parameters ell Q :=
  ⟨definition514Equation561ForwardRHS
      (definition514QNormalizedMarkedExactFAtRoot marked), by
    unfold Definition514Equation561CanonicalNonrootCarrier
    rw [definition514Equation561ForwardRHS_QNormalized_nonrootLabels,
      definition514Equation561ForwardRHS_QNormalized_totalNonrootCount]⟩

@[simp]
theorem definition514Equation561ForwardNormalizedIndependentRHS_val
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514Equation561ForwardNormalizedIndependentRHS marked).1 =
      definition514Equation561ForwardRHS
        (definition514QNormalizedMarkedExactFAtRoot marked) :=
  rfl

/-- Under the paper's proof-part-4 normalization `Q = [1,s]`, the root and
nonroot carriers of the normalized forward point form exactly
`[1,s+n]`. -/
theorem definition514Equation561ForwardRHS_QNormalized_fullLabelInterval
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (hQ : Q = Finset.Icc 1 Q.card) :
    Q ∪
        (definition514Equation561ForwardRHS
          (definition514QNormalizedMarkedExactFAtRoot marked)
          ).ambientNonrootLabels =
      Finset.Icc 1
        (Q.card + marked.molecule.1.data.layers.nonrootLineNumber) := by
  rw [definition514Equation561ForwardRHS_QNormalized_nonrootLabels]
  let n := marked.molecule.1.data.layers.nonrootLineNumber
  have hnonroot :
      definition514CanonicalNonrootLabelSet Q n =
        definition514Equation569CanonicalLabelsAtTotal Q.card n := by
    unfold definition514Equation569CanonicalLabelsAtTotal
    rw [hQ]
    simp
  have hcanonical :=
    definition514Equation569CanonicalRoot_union_nonroot Q.card n
  change Q ∪ definition514CanonicalNonrootLabelSet Q n =
    Finset.Icc 1 (Q.card + n)
  calc
    Q ∪ definition514CanonicalNonrootLabelSet Q n =
        Finset.Icc 1 Q.card ∪
          definition514CanonicalNonrootLabelSet Q n := by
      exact congrArg
        (fun roots => roots ∪ definition514CanonicalNonrootLabelSet Q n) hQ
    _ = Finset.Icc 1 Q.card ∪
          definition514Equation569CanonicalLabelsAtTotal Q.card n := by
      exact congrArg (Finset.Icc 1 Q.card ∪ ·) hnonroot
    _ = Finset.Icc 1 (Q.card + n) := hcanonical

/-! ## Conditional inverse disjoint-union reconstruction frontier -/

/-- Exact data that a finite disjoint-union reconstruction theorem must
produce for an independent right-hand-side realization.

The ambient field is already a marked exact-F subtype: this is where closure
of all Definition-5.7 clauses under the iterated union is required.  The
remaining fields demand recovery of the retained marked representative, the
literal discarded-root labels, every normalized single-root representative,
the ambient nonroot carrier, every component block, and the displayed order.
They are deliberately stronger than cardinality equalities. -/
structure Definition514Equation561ExactFComponentReconstruction
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) where
  ambient : Definition514MarkedExactFAtRoot parameters ell Q
  retainedIso : Definition514AnyRootMarkedExactFIso
    (canonicalRetainedAnyRootMarkedExactF ambient)
    realization.retainedRepresentative
  discardedRootEquiv :
    Definition514SingleRoot ambient.molecule ambient.previousLabels ≃
      Definition514Equation561DiscardedRoot rhs.classChoice
  discardedRootEquiv_label : ∀ root,
    (discardedRootEquiv root).1 = ambient.molecule.1.labels root.1
  singleIso : ∀ root,
    LabeledMoleculeIso
      (definition514NormalizedSingleComponent ambient.molecule
        ambient.previousLabels root)
      (realization.singleRepresentatives (discardedRootEquiv root)).1
  ambientNonrootLabels_eq :
    ambient.molecule.1.labels.nonrootLabelSet
        ambient.molecule.1.data.layers = rhs.ambientNonrootLabels
  componentBlock_eq : ∀ part,
    definition514ActualComponentNonrootLabelSet ambient.molecule
        ambient.previousLabels part =
      realization.componentBlocks
        ((Equiv.optionCongr discardedRootEquiv) part)
  componentOrder_eq : rhs.componentOrder =
    (Finset.univ : Finset (Option
      (Definition514SingleRoot ambient.molecule
        ambient.previousLabels))).toList.map
      (Equiv.optionCongr discardedRootEquiv)

namespace Definition514Equation561ExactFComponentReconstruction

/-- The reconstructed ambient decoder recovers the retained literal root
set.  This follows from the actual retained isomorphism and is not an extra
cardinality premise. -/
theorem retainedRootLabels_recovered
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561ExactFComponentReconstruction realization) :
    definition514CanonicalRetainedRootLabels reconstruction.ambient =
      rhs.classChoice.retainedRootLabels := by
  calc
    definition514CanonicalRetainedRootLabels reconstruction.ambient =
        (canonicalRetainedAnyRootMarkedExactF
          reconstruction.ambient).rootLabels := rfl
    _ = realization.retainedRepresentative.rootLabels :=
      reconstruction.retainedIso.rootLabels_eq
    _ = rhs.classChoice.retainedRootLabels :=
      realization.retainedRootLabels_eq

/-- The reconstructed decoder recovers the independently selected retained
marked quotient class, including its previous-label marking. -/
theorem retainedClass_recovered
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561ExactFComponentReconstruction realization) :
    definition514AnyRootMarkedExactFClass parameters ell
        (canonicalRetainedAnyRootMarkedExactF reconstruction.ambient) =
      rhs.classChoice.retainedClass := by
  calc
    definition514AnyRootMarkedExactFClass parameters ell
        (canonicalRetainedAnyRootMarkedExactF reconstruction.ambient) =
      definition514AnyRootMarkedExactFClass parameters ell
        realization.retainedRepresentative :=
          Quotient.sound ⟨reconstruction.retainedIso⟩
    _ = rhs.classChoice.retainedClass := realization.retainedClass_eq

/-- The retained previous-label marking is transported linewise by the
reconstruction, exactly as required by the marked quotient relation. -/
theorem retainedPrevious_mem_recovered
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561ExactFComponentReconstruction realization)
    (line :
      (canonicalRetainedAnyRootMarkedExactF
        reconstruction.ambient).marked.molecule.1.data.incidence.Line) :
    realization.retainedRepresentative.marked.molecule.1.labels
          (reconstruction.retainedIso.moleculeIso.dataIso.incidenceIso.lineEquiv
            line) ∈ realization.retainedPreviousLabels ↔
      (canonicalRetainedAnyRootMarkedExactF
        reconstruction.ambient).marked.molecule.1.labels line ∈
        (canonicalRetainedAnyRootMarkedExactF
          reconstruction.ambient).marked.previousLabels :=
  reconstruction.retainedIso.previous_mem_map line

/-- Every independently selected normalized single-root class is recovered
by the canonical decoder of the reconstructed ambient molecule. -/
theorem singleClass_recovered
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561ExactFComponentReconstruction realization)
    (root : Definition514SingleRoot reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels) :
    definition514CanonicalSingleDefinition511TClass
        reconstruction.ambient root =
      rhs.classChoice.singleClasses
        (reconstruction.discardedRootEquiv root) := by
  calc
    definition514CanonicalSingleDefinition511TClass
        reconstruction.ambient root =
      definition511FClass parameters ell 1
        (definition514NormalizedSingleComponentExactT
          reconstruction.ambient.molecule
          reconstruction.ambient.previousLabels root) := rfl
    _ = definition511FClass parameters ell 1
        (realization.singleRepresentatives
          (reconstruction.discardedRootEquiv root)) := by
      apply (definition511FClass_eq_iff parameters ell 1
        (definition514NormalizedSingleComponentExactT
          reconstruction.ambient.molecule
          reconstruction.ambient.previousLabels root)
        (realization.singleRepresentatives
          (reconstruction.discardedRootEquiv root))).mpr
      exact ⟨reconstruction.singleIso root⟩
    _ = rhs.classChoice.singleClasses
        (reconstruction.discardedRootEquiv root) :=
      realization.singleClass_eq _

/-- The recursive allocation itself is represented by exactly the canonical
ambient block list after reconstruction.  This is the explicit
implementation bridge needed before invoking `blocks_injective`; no carrier
identity is inferred from the multinomial count. -/
theorem allocationBlocks_recovered
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561ExactFComponentReconstruction realization) :
    (definition514CanonicalOrderedNonrootLabelAllocation
      reconstruction.ambient.molecule
      reconstruction.ambient.previousLabels).blocks =
        rhs.allocation.blocks := by
  rw [definition514CanonicalOrderedNonrootLabelAllocation_blocks,
    realization.allocation_blocks, reconstruction.componentOrder_eq,
    List.map_map]
  apply List.map_congr_left
  intro part _
  exact reconstruction.componentBlock_eq part

/-- Quotient class of the exact-F ambient molecule supplied by a successful
component reconstruction. -/
def assembledMarkedClass
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561ExactFComponentReconstruction realization) :
    Definition514MarkedExactFAtRootClass parameters ell Q :=
  definition514MarkedExactFAtRootClass parameters ell Q
    reconstruction.ambient

/-- Strong conditional one-sided inverse statement at the current frontier.
An exact-F component reconstruction recovers the retained roots and marked
class, every discarded `T` class, the literal ambient nonroot label carrier,
and the actual ordered block list. -/
theorem definition514Equation561_forward_componentData_recovered_of_exactFComponentReconstruction
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561ExactFComponentReconstruction realization) :
    definition514CanonicalRetainedRootLabels reconstruction.ambient =
        rhs.classChoice.retainedRootLabels ∧
      definition514AnyRootMarkedExactFClass parameters ell
          (canonicalRetainedAnyRootMarkedExactF reconstruction.ambient) =
        rhs.classChoice.retainedClass ∧
      (∀ root,
        definition514CanonicalSingleDefinition511TClass
            reconstruction.ambient root =
          rhs.classChoice.singleClasses
            (reconstruction.discardedRootEquiv root)) ∧
      reconstruction.ambient.molecule.1.labels.nonrootLabelSet
          reconstruction.ambient.molecule.1.data.layers =
        rhs.ambientNonrootLabels ∧
      (definition514CanonicalOrderedNonrootLabelAllocation
        reconstruction.ambient.molecule
        reconstruction.ambient.previousLabels).blocks =
          rhs.allocation.blocks := by
  exact ⟨reconstruction.retainedRootLabels_recovered,
    reconstruction.retainedClass_recovered,
    reconstruction.singleClass_recovered,
    reconstruction.ambientNonrootLabels_eq,
    reconstruction.allocationBlocks_recovered⟩

end Definition514Equation561ExactFComponentReconstruction

end

end Boltzmann.HardSphere
