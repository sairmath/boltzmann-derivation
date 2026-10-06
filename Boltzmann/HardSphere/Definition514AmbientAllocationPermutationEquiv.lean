module

public import Boltzmann.HardSphere.Definition514MarkedOrbitProductReindexing

/-!
# Constructive ambient-permutation decomposition for equation (5.61)

The conditional carrier certificate in
`Definition514MarkedOrbitProductReindexing` asks for an equivalence between
the root-fixing permutation group of the reconstructed ambient molecule and
the sigma of

* a genuine ordered allocation of its ambient nonroot labels, and
* one genuine root-fixing permutation on every realized component.

This module constructs that equivalence from the pointwise data
already present in the permutation-robust reconstruction.  The construction
never turns the factorial cardinality identity into an equivalence.

For each allocation `A`, its disjointness and exhaustion laws give a
value-preserving equivalence

`ambient labels ≃ Σ component, labels in the A-block of that component`.

The distinguished stored allocation supplies the reference fibers.  A
general allocation fiber is matched to its reference fiber by the unique
increasing equivalence between the two finite subsets of `Nat`; this is an
explicit ordered-label chart, not an arbitrary same-cardinality choice.
The independently realized component line carrier is matched to the
reference block through its actual line labeling and the explicit label
equivalence stored in the realization.  These charts make the inverse map
from allocation-and-component permutations completely explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-! ## Small value-preserving carrier equivalences -/

/-- Transport between subtypes of literally equal finsets without changing
the underlying value. -/
private def c635FinsetSubtypeEquivOfEq {s t : Finset ℕ} (h : s = t) :
    {value : ℕ // value ∈ s} ≃ {value : ℕ // value ∈ t} where
  toFun value := ⟨value.1, by simpa only [h] using value.2⟩
  invFun value := ⟨value.1, by simpa only [h] using value.2⟩
  left_inv value := Subtype.ext rfl
  right_inv value := Subtype.ext rfl

@[simp]
private theorem c635FinsetSubtypeEquivOfEq_apply_val
    {s t : Finset ℕ} (h : s = t) (value : {value : ℕ // value ∈ s}) :
    (c635FinsetSubtypeEquivOfEq h value).1 = value.1 :=
  rfl

@[simp]
private theorem c635FinsetSubtypeEquivOfEq_symm_apply_val
    {s t : Finset ℕ} (h : s = t) (value : {value : ℕ // value ∈ t}) :
    ((c635FinsetSubtypeEquivOfEq h).symm value).1 = value.1 :=
  rfl

/-- Membership in a finite union folded from a list is witnessed by one
literal member block. -/
private theorem c635_mem_foldr_union_iff
    (value : ℕ) (blocks : List (Finset ℕ)) :
    value ∈ blocks.foldr (· ∪ ·) ∅ ↔
      ∃ block ∈ blocks, value ∈ block := by
  induction blocks with
  | nil => simp
  | cons block blocks ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨other, hother, hvalue⟩)
        · exact ⟨block, Or.inl rfl, h⟩
        · exact ⟨other, Or.inr hother, hvalue⟩
      · rintro ⟨other, rfl | hother, hvalue⟩
        · exact Or.inl hvalue
        · exact Or.inr ⟨other, hother, hvalue⟩

/-! ## Every recursive allocation is an actual dependent partition -/

/-- Every ambient label belongs to one component block of an arbitrary
ordered allocation.  The proof reads the recursive allocation's exact block
union; it does not use a total-cardinality argument. -/
private theorem c635AnyAllocationComponentBlock_cover
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs)
    {value : ℕ} (hvalue : value ∈ rhs.ambientNonrootLabels) :
    ∃ part : Definition514Equation561Component rhs.classChoice,
      value ∈ definition514Equation561AnyAllocationComponentBlock rhs
        allocation part := by
  have hfold :
      (rhs.componentOrder.map
        (definition514Equation561AnyAllocationComponentBlock rhs allocation)
      ).foldr (· ∪ ·) ∅ = rhs.ambientNonrootLabels := by
    rw [← definition514Equation561AnyAllocationBlocks_eq_componentMap]
    exact allocation.blocks_union_eq
  have hmember : value ∈
      (rhs.componentOrder.map
        (definition514Equation561AnyAllocationComponentBlock rhs allocation)
      ).foldr (· ∪ ·) ∅ := by
    rw [hfold]
    exact hvalue
  obtain ⟨block, hblock, hvalueBlock⟩ :=
    (c635_mem_foldr_union_iff value _).mp hmember
  obtain ⟨part, _, rfl⟩ := List.mem_map.mp hblock
  exact ⟨part, hvalueBlock⟩

/-- Forget the component tag of a label in one allocation block. -/
private def c635AllocationFamilyInclusion
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs) :
    (Σ part : Definition514Equation561Component rhs.classChoice,
      {value : ℕ // value ∈
        definition514Equation561AnyAllocationComponentBlock rhs allocation
          part}) →
      {value : ℕ // value ∈ rhs.ambientNonrootLabels}
  | ⟨part, value⟩ =>
      ⟨value.1,
        definition514Equation561AnyAllocationComponentBlock_subset
          rhs allocation part value.2⟩

/-- Disjoint allocation blocks make the tag-forgetting map injective. -/
private theorem c635AllocationFamilyInclusion_injective
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs) :
    Function.Injective (c635AllocationFamilyInclusion rhs allocation) := by
  rintro ⟨first, firstValue⟩ ⟨second, secondValue⟩ heq
  have hvalue : firstValue.1 = secondValue.1 :=
    congrArg Subtype.val heq
  by_cases hpart : first = second
  · subst second
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hvalue))
  · have hdisjoint :=
      definition514Equation561AnyAllocationComponentBlock_disjoint
        rhs allocation hpart
    exfalso
    exact (Finset.disjoint_left.mp hdisjoint) firstValue.2
      (hvalue.symm ▸ secondValue.2)

/-- Exact block exhaustion makes the tag-forgetting map surjective. -/
private theorem c635AllocationFamilyInclusion_surjective
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs) :
    Function.Surjective (c635AllocationFamilyInclusion rhs allocation) := by
  intro value
  obtain ⟨part, hpart⟩ :=
    c635AnyAllocationComponentBlock_cover rhs allocation value.2
  exact ⟨⟨part, ⟨value.1, hpart⟩⟩, Subtype.ext rfl⟩

/-- Every genuine ordered allocation is exactly a dependent partition of
the ambient label carrier.  Both directions preserve the literal `Nat`
label. -/
private def c635AllocationFamilyEquiv
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs) :
    {value : ℕ // value ∈ rhs.ambientNonrootLabels} ≃
      (Σ part : Definition514Equation561Component rhs.classChoice,
        {value : ℕ // value ∈
          definition514Equation561AnyAllocationComponentBlock rhs allocation
            part}) :=
  (Equiv.ofBijective (c635AllocationFamilyInclusion rhs allocation)
    ⟨c635AllocationFamilyInclusion_injective rhs allocation,
      c635AllocationFamilyInclusion_surjective rhs allocation⟩).symm

@[simp]
private theorem c635AllocationFamilyEquiv_symm_apply_val
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs)
    (entry : Σ part : Definition514Equation561Component rhs.classChoice,
      {value : ℕ // value ∈
        definition514Equation561AnyAllocationComponentBlock rhs allocation
          part}) :
    ((c635AllocationFamilyEquiv rhs allocation).symm entry).1 = entry.2.1 :=
  rfl

/-- A label already known to lie in a displayed block is decoded with that
exact component tag. -/
private theorem c635AllocationFamilyEquiv_apply_of_mem
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs)
    (part : Definition514Equation561Component rhs.classChoice)
    (value : ℕ)
    (hvalue : value ∈
      definition514Equation561AnyAllocationComponentBlock rhs allocation
        part) :
    c635AllocationFamilyEquiv rhs allocation
        ⟨value,
          definition514Equation561AnyAllocationComponentBlock_subset
            rhs allocation part hvalue⟩ =
      ⟨part, ⟨value, hvalue⟩⟩ := by
  apply (c635AllocationFamilyEquiv rhs allocation).symm.injective
  rw [(c635AllocationFamilyEquiv rhs allocation).symm_apply_apply]
  exact Subtype.ext rfl

/-! ## Reference blocks and explicit component charts -/

/-- The block occupied by a component in the distinguished stored
allocation.  Choosing this expression as the reference makes the block chart
at the distinguished allocation definitionally self-indexed. -/
private abbrev c635ReferenceBlock
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (part : Definition514Equation561Component rhs.classChoice) : Finset ℕ :=
  definition514Equation561AnyAllocationComponentBlock rhs rhs.allocation part

/-- Reference and arbitrary blocks for the same component have the exact
same prescribed size. -/
private theorem c635ReferenceBlock_card_eq_anyBlock_card
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (c635ReferenceBlock rhs part).card =
      (definition514Equation561AnyAllocationComponentBlock rhs allocation part
      ).card := by
  rw [definition514Equation561AnyAllocationComponentBlock_card,
    definition514Equation561AnyAllocationComponentBlock_card]

/-- The increasing finite-set chart from a component's reference label block
to its block in an arbitrary allocation.  It is built from the order on
literal natural-number labels. -/
private def c635OrderedReferenceBlockEquiv
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    {value : ℕ // value ∈ c635ReferenceBlock rhs part} ≃
      {value : ℕ // value ∈
        definition514Equation561AnyAllocationComponentBlock rhs allocation
          part} := by
  let size := (c635ReferenceBlock rhs part).card
  let sourceOrder := (c635ReferenceBlock rhs part).orderIsoOfFin
    (rfl : (c635ReferenceBlock rhs part).card = size)
  let targetOrder :=
    (definition514Equation561AnyAllocationComponentBlock rhs allocation part
      ).orderIsoOfFin
        (c635ReferenceBlock_card_eq_anyBlock_card rhs allocation part).symm
  exact sourceOrder.symm.toEquiv.trans targetOrder.toEquiv

/-- At the distinguished stored allocation the increasing block chart is
the identity. -/
private theorem c635OrderedReferenceBlockEquiv_stored
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (part : Definition514Equation561Component rhs.classChoice) :
    c635OrderedReferenceBlockEquiv rhs rhs.allocation part = Equiv.refl _ := by
  apply Equiv.ext
  intro value
  change
    ((c635ReferenceBlock rhs part).orderIsoOfFin
      (rfl : (c635ReferenceBlock rhs part).card =
        (c635ReferenceBlock rhs part).card)).toEquiv
      (((c635ReferenceBlock rhs part).orderIsoOfFin
        (rfl : (c635ReferenceBlock rhs part).card =
          (c635ReferenceBlock rhs part).card)).toEquiv.symm value) = value
  exact
    ((c635ReferenceBlock rhs part).orderIsoOfFin
      (rfl : (c635ReferenceBlock rhs part).card =
        (c635ReferenceBlock rhs part).card)).toEquiv.apply_symm_apply value

/-- The reference block is the literal block carried by the simultaneous
realization. -/
private theorem c635ReferenceBlock_eq_realizationBlock
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (_reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (part : Definition514Equation561Component rhs.classChoice) :
    c635ReferenceBlock rhs part = realization.componentBlocks part := by
  calc
    c635ReferenceBlock rhs part =
        definition514Equation561IndependentComponentBlock rhs part :=
      definition514Equation561AnyAllocationComponentBlock_stored rhs part
    _ = realization.componentBlocks part :=
      (Definition514Equation561PermutationRobustExactFComponentReconstruction.realization_componentBlock_eq_independentComponentBlock
          (realization := realization) part).symm

/-- The reference block is also the actual ambient component block selected
pointwise by the permutation-robust reconstruction. -/
private theorem c635ReferenceBlock_eq_actualComponentBlock
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (part : Definition514Equation561Component rhs.classChoice) :
    c635ReferenceBlock rhs part =
      definition514ActualComponentNonrootLabelSet
        reconstruction.ambient.molecule reconstruction.ambient.previousLabels
        (reconstruction.componentEquiv.symm part) := by
  calc
    c635ReferenceBlock rhs part = realization.componentBlocks part :=
      c635ReferenceBlock_eq_realizationBlock reconstruction part
    _ = realization.componentBlocks
        (reconstruction.componentEquiv
          (reconstruction.componentEquiv.symm part)) := by simp
    _ = definition514ActualComponentNonrootLabelSet
        reconstruction.ambient.molecule reconstruction.ambient.previousLabels
        (reconstruction.componentEquiv.symm part) :=
      (reconstruction.componentBlock_eq
        (reconstruction.componentEquiv.symm part)).symm

/-- Explicit line chart from a realized component to its reference ambient
label block.  The construction uses the component's actual line labeling and
the realization's stored label equivalence, followed only by transport along
the proved pointwise block equality. -/
private def c635RealizedLineReferenceBlockEquiv
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (part : Definition514Equation561Component rhs.classChoice) :
    NonrootLine
        (definition514Equation561RealizedMarkedComponent realization part
          ).molecule.1.data.layers ≃
      {value : ℕ // value ∈ c635ReferenceBlock rhs part} := by
  cases part with
  | none =>
      exact
        (nonrootLineEquivNonrootLabelSet
          realization.retainedRepresentative.marked.molecule.1).trans
          (realization.retainedNonrootLabelEquiv.trans
            (c635FinsetSubtypeEquivOfEq
              (c635ReferenceBlock_eq_realizationBlock reconstruction none
                ).symm))
  | some root =>
      exact
        (nonrootLineEquivNonrootLabelSet
          (realization.singleRepresentatives root).1).trans
          ((realization.singleNonrootLabelEquiv root).trans
            (c635FinsetSubtypeEquivOfEq
              (c635ReferenceBlock_eq_realizationBlock reconstruction
                (some root)).symm))

/-- Explicit representation bridge from the realized component's packaged
root stabilizer to the plain permutation of its nonroot-line subtype. -/
private def c635RealizedComponentPermutationEquiv
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    Definition514Equation561RealizedComponentPermutation realization part ≃
      Equiv.Perm
        (NonrootLine
          (definition514Equation561RealizedMarkedComponent realization part
            ).molecule.1.data.layers) :=
  NonrootLinePermutation.equivPermNonrootLine
    (definition514Equation561RealizedMarkedComponent realization part
      ).molecule.1

@[simp]
private theorem c635RealizedComponentPermutationEquiv_one
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    c635RealizedComponentPermutationEquiv realization part
        (1 : Definition514Equation561RealizedComponentPermutation realization
          part) =
      1 := by
  apply Equiv.ext
  intro line
  exact Subtype.ext rfl

/-- Pointwise identity law for conjugation through an explicit carrier
equivalence, stated with the permutation group's `1` notation. -/
private theorem c635PermCongr_one_apply {Source Target : Type*}
    (chart : Source ≃ Target) (value : Target) :
    chart.permCongr (1 : Equiv.Perm Source) value = value := by
  change chart (chart.symm value) = value
  exact chart.apply_symm_apply value

/-- The canonical representation bridge sends the packaged root-stabilizer
identity to the plain nonroot-line identity. -/
@[simp]
private theorem c635NonrootLinePermutationEquiv_one (M : LabeledMolecule) :
    NonrootLinePermutation.equivPermNonrootLine M
        (1 : NonrootLinePermutation M) =
      1 := by
  apply Equiv.ext
  intro line
  exact Subtype.ext rfl

/-! ## Ambient line coordinates and the explicit decoder -/

/-- Identify ambient nonroot lines with the exact independent ambient-label
carrier, preserving the literal label value. -/
private def c635AmbientLineLabelEquiv
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    NonrootLine reconstruction.ambient.molecule.1.data.layers ≃
      {value : ℕ // value ∈ rhs.ambientNonrootLabels} :=
  (nonrootLineEquivNonrootLabelSet reconstruction.ambient.molecule.1).trans
    (c635FinsetSubtypeEquivOfEq reconstruction.ambientNonrootLabels_eq)

/-- Decode one allocation together with all realized-component permutations
to a permutation of the independent ambient label carrier. -/
private def c635DecodeAllocatedLabelPermutation
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (indexed :
      Definition514Equation561AllocatedComponentPermutationCarrier
        realization) :
    Equiv.Perm {value : ℕ // value ∈ rhs.ambientNonrootLabels} :=
  (c635AllocationFamilyEquiv rhs rhs.allocation).trans
    ((Equiv.sigmaCongrRight fun part =>
      ((c635RealizedLineReferenceBlockEquiv reconstruction part).permCongr
        (c635RealizedComponentPermutationEquiv realization part
          (indexed.2 part))).trans
          (c635OrderedReferenceBlockEquiv rhs indexed.1 part)).trans
      (c635AllocationFamilyEquiv rhs indexed.1).symm)

/-- Decode the same data all the way to the ambient root-fixing line
permutation carrier. -/
private def c635DecodeAllocatedPermutation
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    Definition514Equation561AllocatedComponentPermutationCarrier realization
      → NonrootLinePermutation reconstruction.ambient.molecule.1 :=
  fun indexed =>
    (NonrootLinePermutation.equivPermNonrootLine
      reconstruction.ambient.molecule.1).symm
      ((c635AmbientLineLabelEquiv reconstruction).permCongr.symm
        (c635DecodeAllocatedLabelPermutation reconstruction indexed))

/-! ## Exact fiber action of the decoder -/

/-- Every reference block is contained in the ambient independent label
carrier. -/
private theorem c635ReferenceBlock_subset_ambient
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (part : Definition514Equation561Component rhs.classChoice) :
    c635ReferenceBlock rhs part ⊆ rhs.ambientNonrootLabels :=
  definition514Equation561AnyAllocationComponentBlock_subset
    rhs rhs.allocation part

/-- On a label in one reference block, the decoded label permutation applies
exactly the corresponding realized-component permutation and then the
increasing chart into the selected allocation block. -/
private theorem c635DecodeAllocatedLabelPermutation_apply_reference
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (indexed :
      Definition514Equation561AllocatedComponentPermutationCarrier
        realization)
    (part : Definition514Equation561Component rhs.classChoice)
    (value : {value : ℕ // value ∈ c635ReferenceBlock rhs part}) :
    c635DecodeAllocatedLabelPermutation reconstruction indexed
        ⟨value.1, c635ReferenceBlock_subset_ambient rhs part value.2⟩ =
      (c635AllocationFamilyEquiv rhs indexed.1).symm
        ⟨part,
          c635OrderedReferenceBlockEquiv rhs indexed.1 part
            ((c635RealizedLineReferenceBlockEquiv reconstruction part
              ).permCongr
                (c635RealizedComponentPermutationEquiv realization part
                  (indexed.2 part)) value)⟩ := by
  unfold c635DecodeAllocatedLabelPermutation
  rw [Equiv.trans_apply]
  rw [c635AllocationFamilyEquiv_apply_of_mem rhs rhs.allocation part
    value.1 value.2]
  rfl

/-- Value-level form of the preceding exact fiber action. -/
private theorem c635DecodeAllocatedLabelPermutation_apply_reference_val
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (indexed :
      Definition514Equation561AllocatedComponentPermutationCarrier
        realization)
    (part : Definition514Equation561Component rhs.classChoice)
    (value : {value : ℕ // value ∈ c635ReferenceBlock rhs part}) :
    (c635DecodeAllocatedLabelPermutation reconstruction indexed
        ⟨value.1, c635ReferenceBlock_subset_ambient rhs part value.2⟩).1 =
      (c635OrderedReferenceBlockEquiv rhs indexed.1 part
        ((c635RealizedLineReferenceBlockEquiv reconstruction part).permCongr
          (c635RealizedComponentPermutationEquiv realization part
            (indexed.2 part)) value)).1 := by
  rw [c635DecodeAllocatedLabelPermutation_apply_reference]
  exact c635AllocationFamilyEquiv_symm_apply_val rhs indexed.1 _

/-- The global natural-number extension of a decoded label permutation sends
each reference block onto exactly the selected allocation block.  This is an
image theorem for the explicit fiber equivalence, not a consequence of equal
cardinalities. -/
private theorem c635ReferenceBlock_image_decode_eq_allocationBlock
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (indexed :
      Definition514Equation561AllocatedComponentPermutationCarrier
        realization)
    (part : Definition514Equation561Component rhs.classChoice) :
    (c635ReferenceBlock rhs part).image
        (c635DecodeAllocatedLabelPermutation reconstruction indexed
          ).extendSubtype =
      definition514Equation561AnyAllocationComponentBlock rhs indexed.1
        part := by
  ext targetValue
  constructor
  · intro htarget
    obtain ⟨sourceValue, hsource, hvalue⟩ := Finset.mem_image.mp htarget
    let source : {value : ℕ // value ∈ c635ReferenceBlock rhs part} :=
      ⟨sourceValue, hsource⟩
    have hextend :
        (c635DecodeAllocatedLabelPermutation reconstruction indexed
          ).extendSubtype sourceValue =
          c635DecodeAllocatedLabelPermutation reconstruction indexed
            ⟨sourceValue,
              c635ReferenceBlock_subset_ambient rhs part hsource⟩ :=
      Equiv.extendSubtype_apply_of_mem _ sourceValue
        (c635ReferenceBlock_subset_ambient rhs part hsource)
    have hdecoded :=
      c635DecodeAllocatedLabelPermutation_apply_reference_val
        reconstruction indexed part source
    rw [hextend, hdecoded] at hvalue
    rw [← hvalue]
    exact (c635OrderedReferenceBlockEquiv rhs indexed.1 part
      ((c635RealizedLineReferenceBlockEquiv reconstruction part).permCongr
        (c635RealizedComponentPermutationEquiv realization part
          (indexed.2 part)) source)).2
  · intro htarget
    let target : {value : ℕ // value ∈
        definition514Equation561AnyAllocationComponentBlock rhs indexed.1
          part} := ⟨targetValue, htarget⟩
    let fiberEquiv :
        {value : ℕ // value ∈ c635ReferenceBlock rhs part} ≃
          {value : ℕ // value ∈
            definition514Equation561AnyAllocationComponentBlock rhs indexed.1
              part} :=
      ((c635RealizedLineReferenceBlockEquiv reconstruction part).permCongr
        (c635RealizedComponentPermutationEquiv realization part
          (indexed.2 part))).trans
          (c635OrderedReferenceBlockEquiv rhs indexed.1 part)
    let source := fiberEquiv.symm target
    refine Finset.mem_image.mpr ⟨source.1, source.2, ?_⟩
    have hextend :
        (c635DecodeAllocatedLabelPermutation reconstruction indexed
          ).extendSubtype source.1 =
          c635DecodeAllocatedLabelPermutation reconstruction indexed
            ⟨source.1,
              c635ReferenceBlock_subset_ambient rhs part source.2⟩ :=
      Equiv.extendSubtype_apply_of_mem _ source.1
        (c635ReferenceBlock_subset_ambient rhs part source.2)
    rw [hextend,
      c635DecodeAllocatedLabelPermutation_apply_reference_val]
    exact congrArg Subtype.val (fiberEquiv.apply_symm_apply target)

/-! ## The distinguished identity datum -/

/-- Decoding the stored allocation with identity permutations on every
realized component gives the identity permutation of ambient labels. -/
private theorem c635DecodeAllocatedLabelPermutation_stored_identity
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    c635DecodeAllocatedLabelPermutation reconstruction
        ⟨rhs.allocation, fun _ => 1⟩ = 1 := by
  apply Equiv.ext
  intro value
  change c635DecodeAllocatedLabelPermutation reconstruction
    ⟨rhs.allocation, fun _ => 1⟩ value = value
  let entry := c635AllocationFamilyEquiv rhs rhs.allocation value
  rcases hentry : entry with ⟨part, blockValue⟩
  have hvalue : value =
      (c635AllocationFamilyEquiv rhs rhs.allocation).symm
        ⟨part, blockValue⟩ := by
    rw [← hentry]
    exact ((c635AllocationFamilyEquiv rhs rhs.allocation).symm_apply_apply
      value).symm
  subst value
  unfold c635DecodeAllocatedLabelPermutation
  rw [Equiv.trans_apply, Equiv.trans_apply]
  rw [(c635AllocationFamilyEquiv rhs rhs.allocation).apply_symm_apply
    ⟨part, blockValue⟩]
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    c635RealizedComponentPermutationEquiv_one,
    c635OrderedReferenceBlockEquiv_stored, Equiv.refl_apply,
    c635PermCongr_one_apply]

/-- Consequently the line-level decoder sends the distinguished datum to the
identity element of the ambient root stabilizer. -/
private theorem c635DecodeAllocatedPermutation_stored_identity
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    c635DecodeAllocatedPermutation reconstruction
        ⟨rhs.allocation, fun _ => 1⟩ = 1 := by
  unfold c635DecodeAllocatedPermutation
  rw [c635DecodeAllocatedLabelPermutation_stored_identity]
  apply (NonrootLinePermutation.equivPermNonrootLine
    reconstruction.ambient.molecule.1).injective
  rw [(NonrootLinePermutation.equivPermNonrootLine
      reconstruction.ambient.molecule.1).apply_symm_apply,
    c635NonrootLinePermutationEquiv_one]
  apply Equiv.ext
  intro line
  exact c635PermCongr_one_apply
    (c635AmbientLineLabelEquiv reconstruction).symm line

/-! ## Injectivity of the decoder -/

/-- Equality of decoded ambient permutations first forces equality of the
literal ordered allocations, because each output block is the image of its
corresponding reference block. -/
private theorem c635DecodeAllocatedPermutation_allocation_eq
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (first second :
      Definition514Equation561AllocatedComponentPermutationCarrier
        realization)
    (heq : c635DecodeAllocatedPermutation reconstruction first =
      c635DecodeAllocatedPermutation reconstruction second) :
    first.1 = second.1 := by
  have hlabel :
      c635DecodeAllocatedLabelPermutation reconstruction first =
        c635DecodeAllocatedLabelPermutation reconstruction second := by
    apply (c635AmbientLineLabelEquiv reconstruction).permCongr.symm.injective
    apply (NonrootLinePermutation.equivPermNonrootLine
      reconstruction.ambient.molecule.1).symm.injective
    exact heq
  apply Proposition516OrderedLabelAllocation.blocks_injective
  rw [definition514Equation561AnyAllocationBlocks_eq_componentMap,
    definition514Equation561AnyAllocationBlocks_eq_componentMap]
  apply List.map_congr_left
  intro part _
  calc
    definition514Equation561AnyAllocationComponentBlock rhs first.1 part =
        (c635ReferenceBlock rhs part).image
          (c635DecodeAllocatedLabelPermutation reconstruction first
            ).extendSubtype :=
      (c635ReferenceBlock_image_decode_eq_allocationBlock reconstruction
        first part).symm
    _ = (c635ReferenceBlock rhs part).image
          (c635DecodeAllocatedLabelPermutation reconstruction second
            ).extendSubtype := by rw [hlabel]
    _ = definition514Equation561AnyAllocationComponentBlock rhs second.1
        part :=
      c635ReferenceBlock_image_decode_eq_allocationBlock reconstruction
        second part

/-- Once the allocation is fixed, equality of decoded ambient permutations
forces equality of every component permutation by cancellation through the
explicit fiber charts. -/
private theorem c635DecodeAllocatedPermutation_components_eq
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (allocation : Definition514Equation561AllocationCarrier rhs)
    (first second :
      Definition514Equation561ComponentPermutationProduct realization)
    (heq : c635DecodeAllocatedPermutation reconstruction ⟨allocation, first⟩ =
      c635DecodeAllocatedPermutation reconstruction
        ⟨allocation, second⟩) :
    first = second := by
  have hlabel :
      c635DecodeAllocatedLabelPermutation reconstruction
          ⟨allocation, first⟩ =
        c635DecodeAllocatedLabelPermutation reconstruction
          ⟨allocation, second⟩ := by
    apply (c635AmbientLineLabelEquiv reconstruction).permCongr.symm.injective
    apply (NonrootLinePermutation.equivPermNonrootLine
      reconstruction.ambient.molecule.1).symm.injective
    exact heq
  funext part
  apply (c635RealizedComponentPermutationEquiv realization part).injective
  apply Equiv.ext
  intro line
  let lineChart := c635RealizedLineReferenceBlockEquiv reconstruction part
  let referenceValue := lineChart line
  let ambientValue : {value : ℕ // value ∈ rhs.ambientNonrootLabels} :=
    ⟨referenceValue.1,
      c635ReferenceBlock_subset_ambient rhs part referenceValue.2⟩
  have hpoint := DFunLike.congr_fun hlabel ambientValue
  have hpointVal := congrArg Subtype.val hpoint
  rw [c635DecodeAllocatedLabelPermutation_apply_reference_val
      reconstruction ⟨allocation, first⟩ part referenceValue,
    c635DecodeAllocatedLabelPermutation_apply_reference_val
      reconstruction ⟨allocation, second⟩ part referenceValue]
      at hpointVal
  have hfiber :
      lineChart.permCongr
          (c635RealizedComponentPermutationEquiv realization part
            (first part)) referenceValue =
        lineChart.permCongr
          (c635RealizedComponentPermutationEquiv realization part
            (second part)) referenceValue := by
    apply (c635OrderedReferenceBlockEquiv rhs allocation part).injective
    exact Subtype.ext hpointVal
  have href : lineChart.symm referenceValue = line := by
    exact lineChart.symm_apply_apply line
  rw [Equiv.permCongr_apply, Equiv.permCongr_apply, href] at hfiber
  have hline :
      lineChart
          (c635RealizedComponentPermutationEquiv realization part
            (first part) line) =
        lineChart
          (c635RealizedComponentPermutationEquiv realization part
            (second part) line) :=
    hfiber
  exact lineChart.injective hline

/-- The explicit allocation-and-component decoder is injective. -/
private theorem c635DecodeAllocatedPermutation_injective
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    Function.Injective (c635DecodeAllocatedPermutation reconstruction) := by
  intro first second heq
  have hallocation :=
    c635DecodeAllocatedPermutation_allocation_eq reconstruction first second
      heq
  rcases first with ⟨firstAllocation, firstComponents⟩
  rcases second with ⟨secondAllocation, secondComponents⟩
  dsimp only at hallocation
  subst secondAllocation
  exact Sigma.ext rfl (heq_of_eq
    (c635DecodeAllocatedPermutation_components_eq reconstruction
      firstAllocation firstComponents secondComponents heq))

/-! ## Constructive encoding of an arbitrary ambient permutation -/

/-- A permutation of one finite label subtype extends to a natural-number
permutation whose image of that same finset is exactly the finset itself. -/
private theorem c635_extendSubtype_image_self
    (labels : Finset ℕ) (sigma : Equiv.Perm labels) :
    labels.image sigma.extendSubtype = labels := by
  apply Finset.eq_of_subset_of_card_le
  · intro value hvalue
    obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp hvalue
    exact Equiv.extendSubtype_mem sigma source hsource
  · rw [Finset.card_image_of_injective _ sigma.extendSubtype.injective]

/-- Transport a recursive ordered allocation through an actual permutation
of natural-number labels carrying the source label finset onto the target
label finset. -/
private noncomputable def c635MapOrderedLabelAllocation
    (sigma : Equiv.Perm ℕ) {sourceLabels targetLabels : Finset ℕ}
    {sizes : List ℕ} (hlabels : sourceLabels.image sigma = targetLabels) :
    Proposition516OrderedLabelAllocation sourceLabels sizes →
      Proposition516OrderedLabelAllocation targetLabels sizes := by
  induction sizes generalizing sourceLabels targetLabels with
  | nil =>
      intro allocation
      have hsource : sourceLabels = ∅ := allocation.down.down
      have htarget : targetLabels = ∅ := by
        rw [← hlabels, hsource]
        simp
      exact ULift.up (PLift.up htarget)
  | cons size sizes ih =>
      intro allocation
      let sourceChosen : Finset ℕ := allocation.1.1
      have hsourceChosen := Finset.mem_powersetCard.mp allocation.1.2
      let targetChosenFinset : Finset ℕ := sourceChosen.image sigma
      have htargetSubset : targetChosenFinset ⊆ targetLabels := by
        intro value hvalue
        obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp hvalue
        rw [← hlabels]
        exact Finset.mem_image.mpr
          ⟨source, hsourceChosen.1 hsource, rfl⟩
      have htargetCard : targetChosenFinset.card = size := by
        change (sourceChosen.image sigma).card = size
        rw [Finset.card_image_of_injective _ sigma.injective]
        exact hsourceChosen.2
      let targetChosen : targetLabels.powersetCard size :=
        ⟨targetChosenFinset,
          Finset.mem_powersetCard.mpr ⟨htargetSubset, htargetCard⟩⟩
      have hremaining :
          (sourceLabels \ sourceChosen).image sigma =
            targetLabels \ targetChosen.1 := by
        rw [Finset.image_sdiff sourceLabels sourceChosen sigma.injective,
          hlabels]
      exact ⟨targetChosen, ih hremaining allocation.2⟩

/-- Transport acts on every recursive allocation block by literal finset
image in the same displayed order. -/
private theorem c635MapOrderedLabelAllocation_blocks
    (sigma : Equiv.Perm ℕ) {sourceLabels targetLabels : Finset ℕ}
    {sizes : List ℕ} (hlabels : sourceLabels.image sigma = targetLabels)
    (allocation :
      Proposition516OrderedLabelAllocation sourceLabels sizes) :
    (c635MapOrderedLabelAllocation sigma hlabels allocation).blocks =
      allocation.blocks.map (Finset.image sigma) := by
  induction sizes generalizing sourceLabels targetLabels with
  | nil => rfl
  | cons size sizes ih =>
      let sourceChosen : Finset ℕ := allocation.1.1
      let targetChosenFinset : Finset ℕ := sourceChosen.image sigma
      have hsourceChosen := Finset.mem_powersetCard.mp allocation.1.2
      have htargetSubset : targetChosenFinset ⊆ targetLabels := by
        intro value hvalue
        obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp hvalue
        rw [← hlabels]
        exact Finset.mem_image.mpr
          ⟨source, hsourceChosen.1 hsource, rfl⟩
      have htargetCard : targetChosenFinset.card = size := by
        change (sourceChosen.image sigma).card = size
        rw [Finset.card_image_of_injective _ sigma.injective]
        exact hsourceChosen.2
      let targetChosen : targetLabels.powersetCard size :=
        ⟨targetChosenFinset,
          Finset.mem_powersetCard.mpr ⟨htargetSubset, htargetCard⟩⟩
      have hremaining :
          (sourceLabels \ sourceChosen).image sigma =
            targetLabels \ targetChosen.1 := by
        rw [Finset.image_sdiff sourceLabels sourceChosen sigma.injective,
          hlabels]
      change targetChosen.1 ::
          (c635MapOrderedLabelAllocation sigma hremaining allocation.2
            ).blocks =
        sourceChosen.image sigma ::
          allocation.2.blocks.map (Finset.image sigma)
      exact List.cons_eq_cons.mpr ⟨rfl, ih hremaining allocation.2⟩

/-- Transport the distinguished allocation through one permutation of the
ambient label subtype. -/
private def c635TransportedAllocation
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (sigma : Equiv.Perm
      {value : ℕ // value ∈ rhs.ambientNonrootLabels}) :
    Definition514Equation561AllocationCarrier rhs :=
  c635MapOrderedLabelAllocation sigma.extendSubtype
    (c635_extendSubtype_image_self rhs.ambientNonrootLabels sigma)
    rhs.allocation

/-- Every component block of the transported allocation is the actual image
of its reference block. -/
private theorem c635TransportedAllocation_componentBlock
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (sigma : Equiv.Perm
      {value : ℕ // value ∈ rhs.ambientNonrootLabels})
    (part : Definition514Equation561Component rhs.classChoice) :
    definition514Equation561AnyAllocationComponentBlock rhs
        (c635TransportedAllocation rhs sigma) part =
      (c635ReferenceBlock rhs part).image sigma.extendSubtype := by
  have hmap :
      rhs.componentOrder.map
          (definition514Equation561AnyAllocationComponentBlock rhs
            (c635TransportedAllocation rhs sigma)) =
        rhs.componentOrder.map
          (fun part =>
            (c635ReferenceBlock rhs part).image sigma.extendSubtype) := by
    rw [← definition514Equation561AnyAllocationBlocks_eq_componentMap,
      c635TransportedAllocation, c635MapOrderedLabelAllocation_blocks,
      definition514Equation561AnyAllocationBlocks_eq_componentMap,
      List.map_map]
    rfl
  have hmem : part ∈ rhs.componentOrder := by
    apply List.mem_toFinset.mp
    rw [rhs.componentOrder_toFinset]
    exact Finset.mem_univ part
  exact List.map_inj_left.mp hmap part hmem

/-- The restriction of an ambient label permutation from one reference block
to its corresponding block in the transported allocation. -/
private def c635TransportedReferenceBlockEquiv
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (sigma : Equiv.Perm
      {value : ℕ // value ∈ rhs.ambientNonrootLabels})
    (part : Definition514Equation561Component rhs.classChoice) :
    {value : ℕ // value ∈ c635ReferenceBlock rhs part} ≃
      {value : ℕ // value ∈
        definition514Equation561AnyAllocationComponentBlock rhs
          (c635TransportedAllocation rhs sigma) part} :=
  (definition514FinsetImageEquiv (c635ReferenceBlock rhs part)
      sigma.extendSubtype).trans
    (c635FinsetSubtypeEquivOfEq
      (c635TransportedAllocation_componentBlock rhs sigma part).symm)

/-- The preceding restriction applies the original subtype permutation to
the literal label value. -/
@[simp]
private theorem c635TransportedReferenceBlockEquiv_apply_val
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (sigma : Equiv.Perm
      {value : ℕ // value ∈ rhs.ambientNonrootLabels})
    (part : Definition514Equation561Component rhs.classChoice)
    (value : {value : ℕ // value ∈ c635ReferenceBlock rhs part}) :
    (c635TransportedReferenceBlockEquiv rhs sigma part value).1 =
      (sigma ⟨value.1,
        c635ReferenceBlock_subset_ambient rhs part value.2⟩).1 := by
  change sigma.extendSubtype value.1 = _
  exact Equiv.extendSubtype_apply_of_mem sigma value.1
    (c635ReferenceBlock_subset_ambient rhs part value.2)

/-- Component permutation which records the restriction of `sigma` after
removing the canonical ordered-block chart, transported back to the genuine
realized component line carrier. -/
private def c635EncodedComponentPermutation
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (sigma : Equiv.Perm
      {value : ℕ // value ∈ rhs.ambientNonrootLabels})
    (part : Definition514Equation561Component rhs.classChoice) :
    Definition514Equation561RealizedComponentPermutation realization part :=
  (c635RealizedComponentPermutationEquiv realization part).symm
    ((c635RealizedLineReferenceBlockEquiv reconstruction part).permCongr.symm
      ((c635TransportedReferenceBlockEquiv rhs sigma part).trans
        (c635OrderedReferenceBlockEquiv rhs
          (c635TransportedAllocation rhs sigma) part).symm))

/-- Full allocation-and-component encoding of one ambient label
permutation. -/
private def c635EncodeLabelPermutation
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (sigma : Equiv.Perm
      {value : ℕ // value ∈ rhs.ambientNonrootLabels}) :
    Definition514Equation561AllocatedComponentPermutationCarrier realization :=
  ⟨c635TransportedAllocation rhs sigma,
    c635EncodedComponentPermutation reconstruction sigma⟩

/-- Constructive right inverse: decoding the allocation obtained by actual
block images and the explicitly conjugated fiber permutations recovers the
original ambient label permutation pointwise. -/
private theorem c635Decode_encode_label
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (sigma : Equiv.Perm
      {value : ℕ // value ∈ rhs.ambientNonrootLabels}) :
    c635DecodeAllocatedLabelPermutation reconstruction
        (c635EncodeLabelPermutation reconstruction sigma) = sigma := by
  apply Equiv.ext
  intro value
  change c635DecodeAllocatedLabelPermutation reconstruction
    (c635EncodeLabelPermutation reconstruction sigma) value = sigma value
  let entry := c635AllocationFamilyEquiv rhs rhs.allocation value
  rcases hentry : entry with ⟨part, referenceValue⟩
  have hvalue : value =
      (c635AllocationFamilyEquiv rhs rhs.allocation).symm
        ⟨part, referenceValue⟩ := by
    rw [← hentry]
    exact ((c635AllocationFamilyEquiv rhs rhs.allocation).symm_apply_apply
      value).symm
  subst value
  have hinput :
      (c635AllocationFamilyEquiv rhs rhs.allocation).symm
          ⟨part, referenceValue⟩ =
        ⟨referenceValue.1,
          c635ReferenceBlock_subset_ambient rhs part referenceValue.2⟩ := by
    apply Subtype.ext
    exact c635AllocationFamilyEquiv_symm_apply_val rhs rhs.allocation
      ⟨part, referenceValue⟩
  have hdecodeAtExactInput :
      (c635DecodeAllocatedLabelPermutation reconstruction
          (c635EncodeLabelPermutation reconstruction sigma)
          ((c635AllocationFamilyEquiv rhs rhs.allocation).symm
            ⟨part, referenceValue⟩)).1 =
        (c635DecodeAllocatedLabelPermutation reconstruction
          (c635EncodeLabelPermutation reconstruction sigma)
          ⟨referenceValue.1,
            c635ReferenceBlock_subset_ambient rhs part referenceValue.2⟩).1 :=
    congrArg
      (fun input =>
        (c635DecodeAllocatedLabelPermutation reconstruction
          (c635EncodeLabelPermutation reconstruction sigma) input).1)
      hinput
  apply Subtype.ext
  rw [hdecodeAtExactInput,
    c635DecodeAllocatedLabelPermutation_apply_reference_val]
  change
    ((c635AllocationFamilyEquiv rhs (c635TransportedAllocation rhs sigma)
      ).symm
      ⟨part,
        c635OrderedReferenceBlockEquiv rhs
          (c635TransportedAllocation rhs sigma) part
          ((c635RealizedLineReferenceBlockEquiv reconstruction part
            ).permCongr
            (c635RealizedComponentPermutationEquiv realization part
              (c635EncodedComponentPermutation reconstruction sigma part))
            referenceValue)⟩).1 = _
  rw [c635AllocationFamilyEquiv_symm_apply_val]
  change
    (c635OrderedReferenceBlockEquiv rhs
      (c635TransportedAllocation rhs sigma) part
      ((c635RealizedLineReferenceBlockEquiv reconstruction part).permCongr
        (c635RealizedComponentPermutationEquiv realization part
          ((c635RealizedComponentPermutationEquiv realization part).symm
            ((c635RealizedLineReferenceBlockEquiv reconstruction part
              ).permCongr.symm
              ((c635TransportedReferenceBlockEquiv rhs sigma part).trans
                (c635OrderedReferenceBlockEquiv rhs
                  (c635TransportedAllocation rhs sigma) part).symm))))
        referenceValue)).1 = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change
    (c635OrderedReferenceBlockEquiv rhs
      (c635TransportedAllocation rhs sigma) part
      (((c635TransportedReferenceBlockEquiv rhs sigma part).trans
        (c635OrderedReferenceBlockEquiv rhs
          (c635TransportedAllocation rhs sigma) part).symm)
        referenceValue)).1 = _
  rw [Equiv.trans_apply, Equiv.apply_symm_apply,
    c635TransportedReferenceBlockEquiv_apply_val]
  exact congrArg Subtype.val
    (congrArg sigma
      (Subtype.ext
        (c635AllocationFamilyEquiv_symm_apply_val rhs rhs.allocation
          ⟨part, referenceValue⟩)))

/-- The allocation-and-component decoder is constructively surjective. -/
private theorem c635DecodeAllocatedPermutation_surjective
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    Function.Surjective (c635DecodeAllocatedPermutation reconstruction) := by
  intro ambientPermutation
  let linePermutation :=
    NonrootLinePermutation.equivPermNonrootLine
      reconstruction.ambient.molecule.1 ambientPermutation
  let labelPermutation :=
    (c635AmbientLineLabelEquiv reconstruction).permCongr linePermutation
  refine ⟨c635EncodeLabelPermutation reconstruction labelPermutation, ?_⟩
  unfold c635DecodeAllocatedPermutation
  rw [c635Decode_encode_label]
  simp only [labelPermutation, linePermutation, Equiv.symm_apply_apply]

/-! ## The constructed carrier equivalence -/

/-- Ambient line permutation expressed on the exact independent ambient
label carrier by conjugation through the actual line-label equivalence. -/
private def c635AmbientPermutationLabelAction
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (ambientPermutation :
      NonrootLinePermutation reconstruction.ambient.molecule.1) :
    Equiv.Perm {value : ℕ // value ∈ rhs.ambientNonrootLabels} :=
  (c635AmbientLineLabelEquiv reconstruction).permCongr
    (NonrootLinePermutation.equivPermNonrootLine
      reconstruction.ambient.molecule.1 ambientPermutation)

/-- Constructed ambient-permutation/allocation-sigma equivalence.  It is the
inverse of the explicit decoder proved injective and constructively
surjective above. -/
def definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    NonrootLinePermutation reconstruction.ambient.molecule.1 ≃
      Definition514Equation561AllocatedComponentPermutationCarrier
        realization :=
  (Equiv.ofBijective (c635DecodeAllocatedPermutation reconstruction)
    ⟨c635DecodeAllocatedPermutation_injective reconstruction,
      c635DecodeAllocatedPermutation_surjective reconstruction⟩).symm

/-- Decoding the constructed forward image recovers the original ambient
permutation literally. -/
@[simp]
private theorem definition514Equation561ConstructedAmbientAllocatedPermutationEquiv_decode
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (ambientPermutation :
      NonrootLinePermutation reconstruction.ambient.molecule.1) :
    c635DecodeAllocatedPermutation reconstruction
        (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstruction ambientPermutation) = ambientPermutation :=
  (Equiv.ofBijective (c635DecodeAllocatedPermutation reconstruction)
    ⟨c635DecodeAllocatedPermutation_injective reconstruction,
      c635DecodeAllocatedPermutation_surjective reconstruction⟩
    ).apply_symm_apply ambientPermutation

/-- The constructed equivalence sends identity to the stored allocation and
identity component permutations. -/
@[simp]
theorem definition514Equation561ConstructedAmbientAllocatedPermutationEquiv_one
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
        reconstruction
        (1 : NonrootLinePermutation reconstruction.ambient.molecule.1) =
      ⟨rhs.allocation, fun _ => 1⟩ := by
  apply c635DecodeAllocatedPermutation_injective reconstruction
  rw [definition514Equation561ConstructedAmbientAllocatedPermutationEquiv_decode,
    c635DecodeAllocatedPermutation_stored_identity]

/-- At every ambient permutation, the allocation selected by the constructed
equivalence is characterized pointwise as the actual image of each reference
block under the induced ambient label action. -/
private theorem definition514Equation561ConstructedAllocation_block_eq_image
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (ambientPermutation :
      NonrootLinePermutation reconstruction.ambient.molecule.1)
    (part : Definition514Equation561Component rhs.classChoice) :
    definition514Equation561AnyAllocationComponentBlock rhs
        (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstruction ambientPermutation).1 part =
      (c635ReferenceBlock rhs part).image
        (c635AmbientPermutationLabelAction reconstruction ambientPermutation
          ).extendSubtype := by
  let indexed :=
    definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
      reconstruction ambientPermutation
  have hdecode :=
    definition514Equation561ConstructedAmbientAllocatedPermutationEquiv_decode
      reconstruction ambientPermutation
  have hlabel :
      c635DecodeAllocatedLabelPermutation reconstruction indexed =
        c635AmbientPermutationLabelAction reconstruction ambientPermutation := by
    let labelBridge :
        NonrootLinePermutation reconstruction.ambient.molecule.1 ≃
          Equiv.Perm {value : ℕ // value ∈ rhs.ambientNonrootLabels} :=
      (NonrootLinePermutation.equivPermNonrootLine
        reconstruction.ambient.molecule.1).trans
        (c635AmbientLineLabelEquiv reconstruction).permCongr
    change c635DecodeAllocatedLabelPermutation reconstruction indexed =
      labelBridge ambientPermutation
    have hwrapped := congrArg labelBridge hdecode
    change labelBridge
        (labelBridge.symm
          (c635DecodeAllocatedLabelPermutation reconstruction indexed)) =
      labelBridge ambientPermutation at hwrapped
    rw [labelBridge.apply_symm_apply] at hwrapped
    exact hwrapped
  calc
    definition514Equation561AnyAllocationComponentBlock rhs indexed.1 part =
        (c635ReferenceBlock rhs part).image
          (c635DecodeAllocatedLabelPermutation reconstruction indexed
            ).extendSubtype :=
      (c635ReferenceBlock_image_decode_eq_allocationBlock reconstruction
        indexed part).symm
    _ = (c635ReferenceBlock rhs part).image
        (c635AmbientPermutationLabelAction reconstruction ambientPermutation
          ).extendSubtype := by rw [hlabel]

/-! ## Comparison with the actual marked relabeling -/

/-- The ambient nonroot-label equivalence induced by the marked relabeling
is pointwise the direct conjugate of the supplied intrinsic line permutation.
This is proved through the actual component-line decoder: no equality of
finite cardinalities is used. -/
private theorem c635MarkedRelabelAmbientNonrootLabelEquiv_apply_val
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (ambientPermutation : NonrootLinePermutation marked.molecule.1)
    (label : {value : ℕ // value ∈
      marked.molecule.1.labels.nonrootLabelSet
        marked.molecule.1.data.layers}) :
    let iso :=
      definition514MarkedRelabelByNonrootPermutationIso marked
        ambientPermutation
    (iso.ambientNonrootLabelEquiv label).1 =
      marked.molecule.1.labels
        (ambientPermutation.1
          ((nonrootLineEquivNonrootLabelSet marked.molecule.1).symm label).1) := by
  let target :=
    definition514MarkedRelabelByNonrootPermutation marked ambientPermutation
  let iso :=
    definition514MarkedRelabelByNonrootPermutationIso marked
      ambientPermutation
  let sourceLine :=
    (nonrootLineEquivNonrootLabelSet marked.molecule.1).symm label
  let sourceEntry :=
    definition514AmbientNonrootLabelEquivComponentLabels marked.molecule
      marked.previousLabels label
  let sourcePart := sourceEntry.1
  let sourceComponentLabel := sourceEntry.2
  let sourceComponentLine :=
    (nonrootLineEquivNonrootLabelSet
      (definition514ComponentPart marked.molecule marked.previousLabels
        sourcePart)).symm sourceComponentLabel
  let targetComponentLabel :=
    iso.actualComponentNonrootLabelEquiv sourcePart sourceComponentLabel
  let targetPart := iso.componentIndexEquiv sourcePart
  let targetComponentLine :=
    (nonrootLineEquivNonrootLabelSet
      (definition514ComponentPart target.molecule target.previousLabels
        targetPart)).symm targetComponentLabel
  have hsourceLineLabel :
      marked.molecule.1.labels sourceLine.1 = label.1 := by
    have hlabel := nonrootLineEquivNonrootLabelSet_apply_val
      marked.molecule.1 sourceLine
    rw [(nonrootLineEquivNonrootLabelSet marked.molecule.1
      ).apply_symm_apply label] at hlabel
    exact hlabel.symm
  have hsourceComponentLabel :
      (definition514ComponentPart marked.molecule marked.previousLabels
        sourcePart).labels sourceComponentLine.1 = sourceComponentLabel.1 := by
    have hlabel := nonrootLineEquivNonrootLabelSet_apply_val
      (definition514ComponentPart marked.molecule marked.previousLabels
        sourcePart) sourceComponentLine
    rw [(nonrootLineEquivNonrootLabelSet
      (definition514ComponentPart marked.molecule marked.previousLabels
        sourcePart)).apply_symm_apply sourceComponentLabel] at hlabel
    exact hlabel.symm
  have hsourceEntryValue : sourceComponentLabel.1 = label.1 :=
    definition514AmbientNonrootLabelEquivComponentLabels_apply_val
      marked.molecule marked.previousLabels label
  have hsourceDecoded :
      definition514ComponentLineEmbedding marked.molecule
          marked.previousLabels sourcePart sourceComponentLine.1 =
        sourceLine.1 := by
    apply marked.molecule.1.labels.injective
    calc
      marked.molecule.1.labels
          (definition514ComponentLineEmbedding marked.molecule
            marked.previousLabels sourcePart sourceComponentLine.1) =
          (definition514ComponentPart marked.molecule marked.previousLabels
            sourcePart).labels sourceComponentLine.1 :=
        definition514ComponentLineEmbedding_label marked.molecule
          marked.previousLabels sourcePart sourceComponentLine.1
      _ = sourceComponentLabel.1 := hsourceComponentLabel
      _ = label.1 := hsourceEntryValue
      _ = marked.molecule.1.labels sourceLine.1 := hsourceLineLabel.symm
  have htransport :=
    iso.actualComponentNonrootLabelEquiv_ambientLine sourcePart
      sourceComponentLabel
  have htargetDecoded :
      definition514ComponentLineEmbedding target.molecule target.previousLabels
          targetPart targetComponentLine.1 = sourceLine.1 := by
    change
      definition514ComponentLineEmbedding target.molecule target.previousLabels
          (iso.componentIndexEquiv sourcePart)
          (((nonrootLineEquivNonrootLabelSet
            (definition514ComponentPart target.molecule target.previousLabels
              (iso.componentIndexEquiv sourcePart))).symm
              (iso.actualComponentNonrootLabelEquiv sourcePart
                sourceComponentLabel)).1) = sourceLine.1
    rw [htransport, hsourceDecoded]
    rfl
  have htargetComponentLabel :
      (definition514ComponentPart target.molecule target.previousLabels
        targetPart).labels targetComponentLine.1 = targetComponentLabel.1 := by
    have hlabel := nonrootLineEquivNonrootLabelSet_apply_val
      (definition514ComponentPart target.molecule target.previousLabels
        targetPart) targetComponentLine
    rw [(nonrootLineEquivNonrootLabelSet
      (definition514ComponentPart target.molecule target.previousLabels
        targetPart)).apply_symm_apply targetComponentLabel] at hlabel
    exact hlabel.symm
  have htargetValue : targetComponentLabel.1 =
      marked.molecule.1.labels (ambientPermutation.1 sourceLine.1) := by
    calc
      targetComponentLabel.1 =
          (definition514ComponentPart target.molecule target.previousLabels
            targetPart).labels targetComponentLine.1 :=
        htargetComponentLabel.symm
      _ = target.molecule.1.labels
          (definition514ComponentLineEmbedding target.molecule
            target.previousLabels targetPart targetComponentLine.1) :=
        (definition514ComponentLineEmbedding_label target.molecule
          target.previousLabels targetPart targetComponentLine.1).symm
      _ = target.molecule.1.labels sourceLine.1 := by rw [htargetDecoded]
      _ = marked.molecule.1.labels (ambientPermutation.1 sourceLine.1) := rfl
  have hdecomposition :=
    iso.ambientNonrootLabelEquiv_componentDecomposition label
  have htargetDecompositionValue :=
    definition514AmbientNonrootLabelEquivComponentLabels_apply_val
      target.molecule target.previousLabels
        (iso.ambientNonrootLabelEquiv label)
  rw [hdecomposition] at htargetDecompositionValue
  exact htargetDecompositionValue.symm.trans htargetValue

/-- On every reference block, the direct independent-label action used by
the constructed carrier equivalence agrees with the ambient label action of
the actual marked relabeling isomorphism. -/
private theorem c635AmbientPermutationLabelAction_eq_relabelAction_on_reference
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (ambientPermutation :
      NonrootLinePermutation reconstruction.ambient.molecule.1)
    (part : Definition514Equation561Component rhs.classChoice)
    (value : ℕ) (hvalue : value ∈ c635ReferenceBlock rhs part) :
    (c635AmbientPermutationLabelAction reconstruction ambientPermutation
      ).extendSubtype value =
      (definition514MarkedRelabelByNonrootPermutationIso
        reconstruction.ambient ambientPermutation
        ).ambientNonrootLabelPermutation value := by
  let ambientLabel : {value : ℕ // value ∈
      reconstruction.ambient.molecule.1.labels.nonrootLabelSet
        reconstruction.ambient.molecule.1.data.layers} :=
    ⟨value, by
      rw [reconstruction.ambientNonrootLabels_eq]
      exact c635ReferenceBlock_subset_ambient rhs part hvalue⟩
  let rhsLabel : {value : ℕ // value ∈ rhs.ambientNonrootLabels} :=
    ⟨value, c635ReferenceBlock_subset_ambient rhs part hvalue⟩
  have hleftExtend :
      (c635AmbientPermutationLabelAction reconstruction ambientPermutation
        ).extendSubtype value =
        (c635AmbientPermutationLabelAction reconstruction ambientPermutation
          rhsLabel).1 :=
    Equiv.extendSubtype_apply_of_mem _ value rhsLabel.2
  have hrightExtend :
      (definition514MarkedRelabelByNonrootPermutationIso
        reconstruction.ambient ambientPermutation
        ).ambientNonrootLabelPermutation value =
      ((definition514MarkedRelabelByNonrootPermutationIso
        reconstruction.ambient ambientPermutation
        ).ambientNonrootLabelEquiv ambientLabel).1 :=
    Definition514MarkedExactFAtRootIso.ambientNonrootLabelPermutation_apply
      (definition514MarkedRelabelByNonrootPermutationIso
        reconstruction.ambient ambientPermutation) ambientLabel
  rw [hleftExtend, hrightExtend,
    c635MarkedRelabelAmbientNonrootLabelEquiv_apply_val]
  rfl

/-! ## Completion of the ambient permutation certificate -/

/-- The allocation selected by the constructed carrier equivalence is
literally the family of actual component nonroot-label blocks in the marked
ambient relabeling.  The component index is transported by the exact marked
isomorphism, exactly as required by the C313 certificate. -/
theorem definition514Equation561ConstructedAllocation_componentBlock_eq
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (ambientPermutation :
      NonrootLinePermutation reconstruction.ambient.molecule.1)
    (part : Definition514Equation561Component rhs.classChoice) :
    definition514Equation561AnyAllocationComponentBlock rhs
        (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstruction ambientPermutation).1 part =
      definition514ActualComponentNonrootLabelSet
        (definition514MarkedRelabelByNonrootPermutation
          reconstruction.ambient ambientPermutation).molecule
        (definition514MarkedRelabelByNonrootPermutation
          reconstruction.ambient ambientPermutation).previousLabels
        ((definition514MarkedRelabelByNonrootPermutationIso
            reconstruction.ambient ambientPermutation).componentIndexEquiv
          (reconstruction.componentEquiv.symm part)) := by
  let relabelIso := definition514MarkedRelabelByNonrootPermutationIso
    reconstruction.ambient ambientPermutation
  calc
    definition514Equation561AnyAllocationComponentBlock rhs
        (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstruction ambientPermutation).1 part =
      (c635ReferenceBlock rhs part).image
        (c635AmbientPermutationLabelAction reconstruction ambientPermutation
          ).extendSubtype :=
      definition514Equation561ConstructedAllocation_block_eq_image
        reconstruction ambientPermutation part
    _ = (c635ReferenceBlock rhs part).image
        relabelIso.ambientNonrootLabelPermutation := by
      apply Finset.image_congr
      intro value hvalue
      exact c635AmbientPermutationLabelAction_eq_relabelAction_on_reference
        reconstruction ambientPermutation part value hvalue
    _ = (definition514ActualComponentNonrootLabelSet
          reconstruction.ambient.molecule reconstruction.ambient.previousLabels
          (reconstruction.componentEquiv.symm part)).image
        relabelIso.ambientNonrootLabelPermutation := by
      rw [c635ReferenceBlock_eq_actualComponentBlock reconstruction part]
    _ = definition514ActualComponentNonrootLabelSet
        (definition514MarkedRelabelByNonrootPermutation
          reconstruction.ambient ambientPermutation).molecule
        (definition514MarkedRelabelByNonrootPermutation
          reconstruction.ambient ambientPermutation).previousLabels
        (relabelIso.componentIndexEquiv
          (reconstruction.componentEquiv.symm part)) :=
      relabelIso.actualComponentNonrootLabelSet_image
        (reconstruction.componentEquiv.symm part)

/-- The permutation-robust reconstruction already contains enough explicit
carrier data to construct the complete ambient allocation certificate.  No
additional cardinality-selected equivalence or component-line chart premise
is required. -/
def definition514Equation561ConstructedAmbientAllocatedPermutationCertificate
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    Definition514Equation561AmbientAllocatedPermutationCertificate
      reconstruction where
  permutationEquiv :=
    definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
      reconstruction
  identity_allocation := by
    exact congrArg Sigma.fst
      (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv_one
        reconstruction)
  identity_componentPermutations := by
    exact congrArg Sigma.snd
      (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv_one
        reconstruction)
  allocation_componentBlock_eq := fun ambientPermutation part =>
    definition514Equation561ConstructedAllocation_componentBlock_eq
      (rhs := rhs) (reconstruction := reconstruction) ambientPermutation part

/-! ## Pointwise ordered fiber action for the nonconstant orbit calculation -/

/-- The literal reference-block label of a realized nonroot line. This is
the existing decoder's chart, not a new cardinality-selected equivalence. -/
abbrev section5Equation561ReferenceLabelEquiv
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction realization)
    (part : Definition514Equation561Component rhs.classChoice) :
    NonrootLine (definition514Equation561RealizedMarkedComponent realization part
      ).molecule.1.data.layers ≃
      {value : ℕ // value ∈
        definition514Equation561AnyAllocationComponentBlock rhs rhs.allocation part} :=
  c635RealizedLineReferenceBlockEquiv reconstruction part

/-- The actual allocation chart is increasing on literal labels. This is
the order retained in the paper's multinomial calculation (5.64)--(5.67). -/
def section5Equation561AllocationBlockOrderIso
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    {value : ℕ // value ∈
      definition514Equation561AnyAllocationComponentBlock rhs rhs.allocation part} ≃o
    {value : ℕ // value ∈
      definition514Equation561AnyAllocationComponentBlock rhs allocation part} :=
  ((c635ReferenceBlock rhs part).orderIsoOfFin
      (rfl : (c635ReferenceBlock rhs part).card =
        (c635ReferenceBlock rhs part).card)).symm.trans
    ((definition514Equation561AnyAllocationComponentBlock rhs allocation part).orderIsoOfFin
      (c635ReferenceBlock_card_eq_anyBlock_card rhs allocation part).symm)

/-- Lift a realized nonroot line into the actual ambient line carrier by
its allocated physical label. The lift uses the same reference chart as the
constructed permutation equivalence. -/
def section5Equation561AmbientNonrootLift
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction realization)
    (part : Definition514Equation561Component rhs.classChoice)
    (line : NonrootLine (definition514Equation561RealizedMarkedComponent realization part
      ).molecule.1.data.layers) :
    NonrootLine reconstruction.ambient.molecule.1.data.layers :=
  (c635AmbientLineLabelEquiv reconstruction).symm
    ⟨(section5Equation561ReferenceLabelEquiv reconstruction part line).1,
      c635ReferenceBlock_subset_ambient rhs part
        (section5Equation561ReferenceLabelEquiv reconstruction part line).2⟩

/-- The ambient lift reads precisely the realized line's allocated label. -/
theorem section5Equation561AmbientNonrootLift_label
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction realization)
    (part : Definition514Equation561Component rhs.classChoice)
    (line : NonrootLine (definition514Equation561RealizedMarkedComponent realization part
      ).molecule.1.data.layers) :
    reconstruction.ambient.molecule.1.labels
        (section5Equation561AmbientNonrootLift reconstruction part line).1 =
      (section5Equation561ReferenceLabelEquiv reconstruction part line).1 := by
  have square := (c635AmbientLineLabelEquiv reconstruction).apply_symm_apply
    ⟨(section5Equation561ReferenceLabelEquiv reconstruction part line).1,
      c635ReferenceBlock_subset_ambient rhs part
        (section5Equation561ReferenceLabelEquiv reconstruction part line).2⟩
  exact congrArg Subtype.val square

/-- Pointwise allocation/permutation compatibility, retaining every
nonconstant component permutation. The ambient relabeled line has exactly
the component-permuted reference label transported by the increasing chart.
No weight invariance, operator covariance, or orbit constancy is assumed. -/
theorem section5Equation561RelabeledAmbientNonrootLift_label
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction realization)
    (ambientPermutation : NonrootLinePermutation reconstruction.ambient.molecule.1)
    (part : Definition514Equation561Component rhs.classChoice)
    (line : NonrootLine (definition514Equation561RealizedMarkedComponent realization part
      ).molecule.1.data.layers) :
    (definition514MarkedRelabelByNonrootPermutation
      reconstruction.ambient ambientPermutation).molecule.1.labels
        (section5Equation561AmbientNonrootLift reconstruction part line).1 =
      (section5Equation561AllocationBlockOrderIso rhs
        (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstruction ambientPermutation).1 part
        (section5Equation561ReferenceLabelEquiv reconstruction part
          (NonrootLinePermutation.equivPermNonrootLine
            (definition514Equation561RealizedMarkedComponent realization part).molecule.1
            ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
              reconstruction ambientPermutation).2 part) line))).1 := by
  let indexed := definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
    reconstruction ambientPermutation
  have decode := definition514Equation561ConstructedAmbientAllocatedPermutationEquiv_decode
    reconstruction ambientPermutation
  have labelDecode : c635DecodeAllocatedLabelPermutation reconstruction indexed =
      c635AmbientPermutationLabelAction reconstruction ambientPermutation := by
    have square := congrArg
      (fun permutation => (c635AmbientLineLabelEquiv reconstruction).permCongr
        (NonrootLinePermutation.equivPermNonrootLine
          reconstruction.ambient.molecule.1 permutation)) decode
    simpa only [indexed, c635AmbientPermutationLabelAction,
      c635DecodeAllocatedPermutation, Equiv.apply_symm_apply] using square
  have square := c635DecodeAllocatedLabelPermutation_apply_reference_val
    reconstruction indexed part
    (section5Equation561ReferenceLabelEquiv reconstruction part line)
  rw [labelDecode] at square
  calc
    _ = (c635AmbientPermutationLabelAction reconstruction ambientPermutation
        ⟨(section5Equation561ReferenceLabelEquiv reconstruction part line).1,
          c635ReferenceBlock_subset_ambient rhs part
            (section5Equation561ReferenceLabelEquiv reconstruction part line).2⟩).1 := rfl
    _ = (c635OrderedReferenceBlockEquiv rhs indexed.1 part
        (c635RealizedLineReferenceBlockEquiv reconstruction part
          (c635RealizedComponentPermutationEquiv realization part
            (indexed.2 part) line))).1 := by
      simpa only [section5Equation561ReferenceLabelEquiv, Equiv.permCongr_apply,
        Equiv.symm_apply_apply] using square
    _ = _ := rfl

/-- The complete within-block order is precisely that of the encoded
component permutation. Allocations move labels increasingly, and therefore
do not collapse or change the component permutation orbit. -/
theorem section5Equation561RelabeledAmbientNonrootLift_lt_iff
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction realization)
    (ambientPermutation : NonrootLinePermutation reconstruction.ambient.molecule.1)
    (part : Definition514Equation561Component rhs.classChoice)
    (first second : NonrootLine
      (definition514Equation561RealizedMarkedComponent realization part).molecule.1.data.layers) :
    (definition514MarkedRelabelByNonrootPermutation
        reconstruction.ambient ambientPermutation).molecule.1.labels
        (section5Equation561AmbientNonrootLift reconstruction part first).1 <
      (definition514MarkedRelabelByNonrootPermutation
        reconstruction.ambient ambientPermutation).molecule.1.labels
        (section5Equation561AmbientNonrootLift reconstruction part second).1 ↔
      (section5Equation561ReferenceLabelEquiv reconstruction part
        (NonrootLinePermutation.equivPermNonrootLine
          (definition514Equation561RealizedMarkedComponent realization part).molecule.1
          ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
            reconstruction ambientPermutation).2 part) first)).1 <
      (section5Equation561ReferenceLabelEquiv reconstruction part
        (NonrootLinePermutation.equivPermNonrootLine
          (definition514Equation561RealizedMarkedComponent realization part).molecule.1
          ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
            reconstruction ambientPermutation).2 part) second)).1 := by
  rw [section5Equation561RelabeledAmbientNonrootLift_label,
    section5Equation561RelabeledAmbientNonrootLift_label]
  exact (section5Equation561AllocationBlockOrderIso rhs
    (definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
      reconstruction ambientPermutation).1 part).lt_iff_lt

/-!
This module constructs only the finite carrier equivalence demanded by the
C313 boundary.  It does not assert the pointwise Penrose product
compatibility, assemble the remaining exact-`F` structural closure, sum over
independent quotient classes, or conclude equation (5.61) or Proposition
5.16.
-/

end

end Boltzmann.HardSphere
