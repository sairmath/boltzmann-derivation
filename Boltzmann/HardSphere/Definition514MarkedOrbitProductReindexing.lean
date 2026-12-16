module

public import Boltzmann.HardSphere.Definition514MarkedPenroseRawTermProvenance
public import Boltzmann.HardSphere.Definition514PermutationRobustReconstruction

/-!
# Finite product reindexing for the marked component orbits in (5.61)

This module keeps the full, generally nonconstant, root-fixing
permutation orbit on every independently selected component of the right hand
side of equation (5.61).  The simultaneous carrier is the sigma of a genuine
ordered nonroot-label allocation and the dependent product of the actual
component permutation types.  Finite Fubini identifies the sum on this
two-stage carrier with the allocation sum of products of separate orbit
sums; the multinomial allocation cardinality and all component factorials
then cancel the ambient factorial exactly.

The component terms below are the genuine unchecked marked equation-(5.42)
Penrose weights.  In particular, their `epsilon` argument remains inside every
term; no orbit is collapsed to a selected representative.  The retained
component keeps its literal arbitrary root set and previous-label marking.
Every discarded component uses the genuine normalized Definition-5.11
representative, the paper root carrier `[1]`, and the empty marking.

An arbitrary independent RHS does not yet provide an assembled ambient
molecule.  Therefore the final ambient reindexing theorem is conditional on
an explicit equivalence between the ambient root-fixing permutation carrier
and the allocation-sigma/component-product carrier.  It also uses a
permutation-robust ambient reconstruction package: retained and discarded
component isomorphisms are stored, but no equality between two independently
chosen component-list orders is demanded.  These are the exact missing
carrier-level certificates; no equivalence is inferred from cardinalities or
from aggregate class identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}

/-! ## Genuine marked representatives for every independent component -/

/-- The literal root-label carrier used by an independently realized
component.  The retained component keeps its arbitrary root finset; each
discarded Definition-5.11 component uses the exact paper carrier `[1]`. -/
def definition514Equation561RealizedComponentRootLabels
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514Equation561Component rhs.classChoice → Finset ℕ
  | none => realization.retainedRepresentative.rootLabels
  | some _ => Finset.Icc 1 1

/-- The actual marked exact-F representative occupying each independent RHS
slot.  No representative is selected by an orbit argument: these are exactly
the representatives already carried by the unconditional C622 realization. -/
def definition514Equation561RealizedMarkedComponent
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514MarkedExactFAtRoot parameters ell
        (definition514Equation561RealizedComponentRootLabels realization part)
  | none => realization.retainedRepresentative.marked
  | some root =>
      { molecule :=
          ⟨(realization.singleRepresentatives root).1,
            (definition57ExactIsFRepresentativeAtRoot_Icc_iff
              parameters ell 1
              (realization.singleRepresentatives root).1).mpr
                (realization.singleRepresentatives root).2⟩
        previousLabels := ∅
        previousLabels_subset := Finset.empty_subset _ }

@[simp]
theorem definition514Equation561RealizedMarkedComponent_none
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    definition514Equation561RealizedMarkedComponent realization none =
      realization.retainedRepresentative.marked :=
  rfl

@[simp]
theorem definition514Equation561RealizedMarkedComponent_some_previousLabels
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    (definition514Equation561RealizedMarkedComponent realization (some root)
      ).previousLabels = ∅ :=
  rfl

@[simp]
theorem definition514Equation561RealizedMarkedComponent_some_molecule
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    (definition514Equation561RealizedMarkedComponent realization (some root)
      ).molecule.1 = (realization.singleRepresentatives root).1 :=
  rfl

/-- The exact root-fixing permutation carrier of each actual component. -/
abbrev Definition514Equation561RealizedComponentPermutation
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :=
  NonrootLinePermutation
    (definition514Equation561RealizedMarkedComponent realization part).molecule.1

/-- Simultaneous, independently chosen root-fixing permutations on every
actual component.  This dependent product retains all nonconstant orbits. -/
abbrev Definition514Equation561ComponentPermutationProduct
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :=
  ∀ part : Definition514Equation561Component rhs.classChoice,
    Definition514Equation561RealizedComponentPermutation realization part

/-! ## Exact block and denominator bridges -/

/-- The actual nonroot-line count of a realized component equals the
cardinality of its literal independently allocated ambient-label block. -/
theorem definition514Equation561RealizedComponent_nonrootLineNumber_eq_blockCard
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561RealizedMarkedComponent realization part
      ).molecule.1.data.layers.nonrootLineNumber =
      (realization.componentBlocks part).card := by
  cases part with
  | none =>
      have hcard := Fintype.card_congr realization.retainedNonrootLabelEquiv
      simpa only [definition514Equation561RealizedMarkedComponent,
        Fintype.card_coe, LineLabeling.card_nonrootLabelSet] using hcard
  | some root =>
      have hcard := Fintype.card_congr
        (realization.singleNonrootLabelEquiv root)
      simpa only [definition514Equation561RealizedMarkedComponent,
        Fintype.card_coe, LineLabeling.card_nonrootLabelSet] using hcard

/-- Each component permutation carrier has exactly the factorial cardinality
of its literal independently allocated block. -/
theorem definition514Equation561RealizedComponentPermutation_card
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    Fintype.card
        (Definition514Equation561RealizedComponentPermutation realization part) =
      (realization.componentBlocks part).card.factorial := by
  rw [NonrootLinePermutation.card,
    definition514Equation561RealizedComponent_nonrootLineNumber_eq_blockCard]

/-- Product-cardinality form of the exact product of component factorials. -/
theorem definition514Equation561ComponentPermutationProduct_card
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Fintype.card
        (Definition514Equation561ComponentPermutationProduct realization) =
      ∏ part : Definition514Equation561Component rhs.classChoice,
        (realization.componentBlocks part).card.factorial := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro part _
  exact definition514Equation561RealizedComponentPermutation_card
    realization part

/-! ## Generic finite Fubini without orbit collapse -/

/-- Sum of products over the genuine dependent component-permutation
carrier.  The component term is arbitrary and may be nonconstant. -/
noncomputable def definition514Equation561ComponentOrbitProductSum
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (term : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514Equation561RealizedComponentPermutation realization part →
        ℝ) : ℝ :=
  ∑ permutations : Definition514Equation561ComponentPermutationProduct
      realization,
    ∏ part, term part (permutations part)

/-- Exact finite Fubini identity for the nonconstant component orbits. -/
theorem definition514Equation561ComponentOrbitProductSum_eq_prod_sum
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (term : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514Equation561RealizedComponentPermutation realization part →
        ℝ) :
    definition514Equation561ComponentOrbitProductSum realization term =
      ∏ part, ∑ permutation, term part permutation := by
  exact (Fintype.prod_sum term).symm

/-- Normalization by the literal product of the exact component factorials.
This is deliberately not replaced by an ambient factorial. -/
noncomputable def definition514Equation561ComponentOrbitProductAverage
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (term : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514Equation561RealizedComponentPermutation realization part →
        ℝ) : ℝ :=
  definition514Equation561ComponentOrbitProductSum realization term /
    ∏ part : Definition514Equation561Component rhs.classChoice,
      ((realization.componentBlocks part).card.factorial : ℝ)

/-- The normalized simultaneous average is exactly the product of the
separately normalized, generally nonconstant component averages. -/
theorem definition514Equation561ComponentOrbitProductAverage_eq_prod_average
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (term : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514Equation561RealizedComponentPermutation realization part →
        ℝ) :
    definition514Equation561ComponentOrbitProductAverage realization term =
      ∏ part,
        (∑ permutation, term part permutation) /
          ((realization.componentBlocks part).card.factorial : ℝ) := by
  rw [definition514Equation561ComponentOrbitProductAverage,
    definition514Equation561ComponentOrbitProductSum_eq_prod_sum]
  exact (Finset.prod_div_distrib _ _).symm

/-! ## Genuine marked equation-(5.42) component terms -/

/-- The dependent family of literal component root-coordinate carriers. -/
abbrev Definition514Equation561RealizedComponentRootConfigurations
    (d : ℕ)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :=
  ∀ part : Definition514Equation561Component rhs.classChoice,
    Definition514RootLabelConfiguration d
      (definition514Equation561RealizedComponentRootLabels realization part)

/-- Exact equivalence between intrinsic root coordinates and the literal
root-label configuration carrier for each realized component. -/
noncomputable def definition514Equation561RealizedComponentRootConfigurationEquiv
    (d : ℕ)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    MoleculeRootConfiguration d
        (definition514Equation561RealizedMarkedComponent realization part
          ).molecule.1.data ≃
      Definition514RootLabelConfiguration d
        (definition514Equation561RealizedComponentRootLabels realization part) :=
  definition514MarkedRootConfigurationLabelEquiv
    (definition514Equation561RealizedMarkedComponent realization part)

/-- The genuine epsilon-weighted equation-(5.42) term on one component and
one root-fixing permutation.  The permutation-dependent marked set and
cumulant carrier are retained literally. -/
noncomputable def definition514Equation561ActualMarkedComponentOrbitTerm
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization) :
    ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514Equation561RealizedComponentPermutation realization part →
        ℝ :=
  fun part permutation ↦
    definition514MarkedEquation542UncheckedPenroseWeight penrose
      (definition514MarkedRelabelByNonrootPermutation
        (definition514Equation561RealizedMarkedComponent realization part)
        permutation)
      epsilon fA
      (cumulant.value
        (definition514MarkedRelabelByNonrootPermutation
          (definition514Equation561RealizedMarkedComponent realization part)
          permutation).previousLabels)
      (roots part)

/-- The separately indexed sum for a genuine marked component is literally
its Definition-5.14 marked orbit sum, with the same epsilon factor and root
configuration. -/
theorem definition514Equation561ActualMarkedComponent_sum_eq_orbitSum
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization)
    (part : Definition514Equation561Component rhs.classChoice) :
    (∑ permutation,
      definition514Equation561ActualMarkedComponentOrbitTerm penrose
        realization epsilon fA cumulant roots part permutation) =
      definition514MarkedEquation542OrbitSum penrose
        (definition514Equation561RealizedMarkedComponent realization part)
        epsilon fA cumulant (roots part) :=
  rfl

/-- Finite Fubini for the actual epsilon-weighted marked component terms.
Every factor on the right is a genuine, potentially nonconstant orbit sum. -/
theorem definition514Equation561ActualMarkedComponentProductSum_eq
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization) :
    definition514Equation561ComponentOrbitProductSum realization
        (definition514Equation561ActualMarkedComponentOrbitTerm penrose
          realization epsilon fA cumulant roots) =
      ∏ part, definition514MarkedEquation542OrbitSum penrose
        (definition514Equation561RealizedMarkedComponent realization part)
        epsilon fA cumulant (roots part) := by
  rw [definition514Equation561ComponentOrbitProductSum_eq_prod_sum]
  apply Finset.prod_congr rfl
  intro part _
  exact definition514Equation561ActualMarkedComponent_sum_eq_orbitSum
    penrose realization epsilon fA cumulant roots part

/-- The exact normalized version: the simultaneous product-orbit average is
the product of the actual marked orbit averages on the retained and every
discarded component. -/
theorem definition514Equation561ActualMarkedComponentProductAverage_eq
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization) :
    definition514Equation561ComponentOrbitProductAverage realization
        (definition514Equation561ActualMarkedComponentOrbitTerm penrose
          realization epsilon fA cumulant roots) =
      ∏ part, definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizedMarkedComponent realization part)
        epsilon fA cumulant (roots part) := by
  rw [definition514Equation561ComponentOrbitProductAverage_eq_prod_average]
  apply Finset.prod_congr rfl
  intro part _
  unfold definition514MarkedEquation542OrbitAverage
  rw [definition514Equation561ActualMarkedComponent_sum_eq_orbitSum,
    definition514Equation561RealizedComponent_nonrootLineNumber_eq_blockCard]

/-! ## The missing allocation layer in (5.64)--(5.67) -/

/-- All ordered allocations of the fixed ambient nonroot-label carrier with
the exact size vector stored by an independent equation-(5.61) RHS.  The
distinguished field `rhs.allocation` is one member of this carrier; it is not
silently identified with the entire carrier. -/
abbrev Definition514Equation561AllocationCarrier
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :=
  Proposition516OrderedLabelAllocation rhs.ambientNonrootLabels
    rhs.allocationSizes

/-- Every allocation in the full carrier has one block at each displayed
component position. -/
theorem definition514Equation561AnyAllocationBlocks_length
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs) :
    allocation.blocks.length = rhs.componentOrder.length := by
  calc
    allocation.blocks.length = rhs.allocationSizes.length := by
      have hlength := congrArg List.length allocation.blocks_card
      simpa using hlength
    _ = rhs.componentOrder.length := by
      rw [rhs.allocationSizes_eq, List.length_map]

/-- Position in an arbitrary allocation corresponding to one independent
component, transported through the exact block-list length equality. -/
noncomputable def definition514Equation561AnyAllocationComponentBlockPosition
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    Fin allocation.blocks.length :=
  Fin.cast (definition514Equation561AnyAllocationBlocks_length rhs allocation
    ).symm (definition514Equation561ComponentPositionEquiv rhs part)

/-- Literal label block occupied by one component in an arbitrary member of
the allocation carrier. -/
noncomputable def definition514Equation561AnyAllocationComponentBlock
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs)
    (part : Definition514Equation561Component rhs.classChoice) : Finset ℕ :=
  allocation.blocks.get
    (definition514Equation561AnyAllocationComponentBlockPosition rhs
      allocation part)

/-- Reading arbitrary-allocation blocks in `rhs.componentOrder` recovers its
literal recursive block list. -/
theorem definition514Equation561AnyAllocationBlocks_eq_componentMap
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs) :
    allocation.blocks = rhs.componentOrder.map
      (definition514Equation561AnyAllocationComponentBlock rhs allocation) := by
  apply List.ext_get (by
    simpa using
      definition514Equation561AnyAllocationBlocks_length rhs allocation)
  intro index hblocks hcomponents
  have horder : index < rhs.componentOrder.length := by
    simpa using hcomponents
  let position : Fin rhs.componentOrder.length := ⟨index, horder⟩
  calc
    allocation.blocks.get ⟨index, hblocks⟩ =
        definition514Equation561AnyAllocationComponentBlock rhs allocation
          (rhs.componentOrder.get position) := by
      unfold definition514Equation561AnyAllocationComponentBlock
        definition514Equation561AnyAllocationComponentBlockPosition
      rw [definition514Equation561ComponentPositionEquiv_orderGet]
      congr
    _ = (rhs.componentOrder.map
          (definition514Equation561AnyAllocationComponentBlock rhs allocation)
        ).get ⟨index, hcomponents⟩ := by
      simp [List.get_eq_getElem, position]

/-- Every arbitrary-allocation component block has exactly its prescribed
quotient-intrinsic nonroot size. -/
theorem definition514Equation561AnyAllocationComponentBlock_card
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561AnyAllocationComponentBlock rhs allocation part
      ).card =
      definition514Equation561ComponentNonrootCount rhs.classChoice part := by
  have hcards := allocation.blocks_card
  rw [definition514Equation561AnyAllocationBlocks_eq_componentMap,
    List.map_map, rhs.allocationSizes_eq] at hcards
  have hmem : part ∈ rhs.componentOrder := by
    apply List.mem_toFinset.mp
    rw [rhs.componentOrder_toFinset]
    exact Finset.mem_univ part
  simpa [Function.comp_apply] using
    (List.map_inj_left.mp hcards part hmem)

/-- Arbitrary-allocation blocks are actual subsets of the ambient nonroot
label carrier. -/
theorem definition514Equation561AnyAllocationComponentBlock_subset
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    definition514Equation561AnyAllocationComponentBlock rhs allocation part ⊆
      rhs.ambientNonrootLabels := by
  apply allocation.block_subset_labels
  unfold definition514Equation561AnyAllocationComponentBlock
  exact List.get_mem _ _

/-- Distinct components receive disjoint literal blocks in every member of
the allocation carrier. -/
theorem definition514Equation561AnyAllocationComponentBlock_disjoint
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (allocation : Definition514Equation561AllocationCarrier rhs)
    {first second : Definition514Equation561Component rhs.classChoice}
    (hne : first ≠ second) :
    Disjoint
      (definition514Equation561AnyAllocationComponentBlock rhs allocation first)
      (definition514Equation561AnyAllocationComponentBlock rhs allocation
        second) := by
  have hposition :
      definition514Equation561AnyAllocationComponentBlockPosition rhs
          allocation first ≠
        definition514Equation561AnyAllocationComponentBlockPosition rhs
          allocation second := by
    intro heq
    apply hne
    apply (definition514Equation561ComponentPositionEquiv rhs).injective
    apply Fin.ext
    simpa [definition514Equation561AnyAllocationComponentBlockPosition] using
      congrArg Fin.val heq
  rcases lt_or_gt_of_ne hposition with hlt | hgt
  · exact allocation.blocks_pairwise_disjoint.rel_get_of_lt hlt
  · exact (allocation.blocks_pairwise_disjoint.rel_get_of_lt hgt).symm

/-- The distinguished allocation's generalized component block is exactly
the C308 independent component block, not merely a same-cardinality set. -/
theorem definition514Equation561AnyAllocationComponentBlock_stored
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (part : Definition514Equation561Component rhs.classChoice) :
    definition514Equation561AnyAllocationComponentBlock rhs rhs.allocation
        part =
      definition514Equation561IndependentComponentBlock rhs part := by
  unfold definition514Equation561AnyAllocationComponentBlock
    definition514Equation561IndependentComponentBlock
  congr

/-- The exact allocation-carrier cardinality is the paper multinomial on
the quotient-intrinsic component sizes.  This theorem counts the carrier; it
does not manufacture a semantic equivalence from the cardinality equality. -/
theorem definition514Equation561AllocationCarrier_card
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    Fintype.card (Definition514Equation561AllocationCarrier rhs) =
      Nat.multinomial Finset.univ
        (definition514Equation561ComponentNonrootCount rhs.classChoice) := by
  rw [proposition516Equation567_orderedLabelAllocation_card]
  · rw [rhs.allocationSizes_eq]
    calc
      (rhs.componentOrder.map
          (definition514Equation561ComponentNonrootCount rhs.classChoice)
        ).multinomial =
          Nat.multinomial rhs.componentOrder.toFinset
            (definition514Equation561ComponentNonrootCount
              rhs.classChoice) :=
        proposition516_listMultinomial_map_eq_finsetMultinomial
          rhs.componentOrder
          (definition514Equation561ComponentNonrootCount rhs.classChoice)
          rhs.componentOrder_nodup
      _ = Nat.multinomial Finset.univ
          (definition514Equation561ComponentNonrootCount rhs.classChoice) := by
        rw [rhs.componentOrder_toFinset]
  · simpa only [rhs.allocationSizes_eq] using rhs.ambientNonrootLabels_card

/-- The ambient nonroot-label count is the `Fintype` sum of the independently
displayed component counts.  The proof uses the stored no-duplicate complete
component order, rather than treating its implementation list as a definitional
copy of `Finset.univ`. -/
theorem definition514Equation561AmbientNonrootCard_eq_sum_componentCounts
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    rhs.ambientNonrootLabels.card =
      ∑ part : Definition514Equation561Component rhs.classChoice,
        definition514Equation561ComponentNonrootCount rhs.classChoice part := by
  calc
    rhs.ambientNonrootLabels.card =
        (rhs.componentOrder.map
          (definition514Equation561ComponentNonrootCount rhs.classChoice)
        ).sum := rhs.ambientNonrootLabels_card
    _ = rhs.componentOrder.toFinset.sum
        (definition514Equation561ComponentNonrootCount rhs.classChoice) :=
      (List.sum_toFinset
        (definition514Equation561ComponentNonrootCount rhs.classChoice)
        rhs.componentOrder_nodup).symm
    _ = ∑ part : Definition514Equation561Component rhs.classChoice,
        definition514Equation561ComponentNonrootCount rhs.classChoice part := by
      rw [rhs.componentOrder_toFinset]

/-- Every literal realization block has its quotient-intrinsic prescribed
size.  This packages the retained and discarded proofs behind one dependent
component statement. -/
theorem definition514Equation561RealizedComponentBlock_card
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (realization.componentBlocks part).card =
      definition514Equation561ComponentNonrootCount rhs.classChoice part := by
  cases part with
  | none => exact realization.retainedBlock_card
  | some root => exact realization.singleBlock_card root

/-- Exact natural-number form of the coefficient calculation in (5.67):
the number of genuine allocations times all component orbit factorials is
the ambient nonroot factorial. -/
theorem definition514Equation561AllocationCard_mul_componentFactorials
    (rhs : Definition514Equation561IndependentRHS parameters ell Q) :
    Fintype.card (Definition514Equation561AllocationCarrier rhs) *
        ∏ part : Definition514Equation561Component rhs.classChoice,
          (definition514Equation561ComponentNonrootCount rhs.classChoice
            part).factorial =
      rhs.ambientNonrootLabels.card.factorial := by
  rw [definition514Equation561AllocationCarrier_card,
    definition514Equation561AmbientNonrootCard_eq_sum_componentCounts]
  simpa [Nat.mul_comm] using
    (Nat.multinomial_spec
      (Finset.univ :
        Finset (Definition514Equation561Component rhs.classChoice))
      (definition514Equation561ComponentNonrootCount rhs.classChoice))

/-- The same exact coefficient identity expressed using the actual literal
blocks of a simultaneous representative realization. -/
theorem definition514Equation561AllocationCard_mul_realizedBlockFactorials
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Fintype.card (Definition514Equation561AllocationCarrier rhs) *
        ∏ part : Definition514Equation561Component rhs.classChoice,
          (realization.componentBlocks part).card.factorial =
      rhs.ambientNonrootLabels.card.factorial := by
  calc
    Fintype.card (Definition514Equation561AllocationCarrier rhs) *
        ∏ part : Definition514Equation561Component rhs.classChoice,
          (realization.componentBlocks part).card.factorial =
      Fintype.card (Definition514Equation561AllocationCarrier rhs) *
        ∏ part : Definition514Equation561Component rhs.classChoice,
          (definition514Equation561ComponentNonrootCount rhs.classChoice
            part).factorial := by
              congr 1
              apply Finset.prod_congr rfl
              intro part _
              rw [definition514Equation561RealizedComponentBlock_card]
    _ = rhs.ambientNonrootLabels.card.factorial :=
      definition514Equation561AllocationCard_mul_componentFactorials rhs

/-! ## Product invariance under the permutation-robust reconstruction -/

/-- A product read in the arbitrary independent component order is exactly
the `Fintype` product over the component carrier. -/
theorem definition514Equation561ComponentOrder_product_eq_fintypeProduct
    {R : Type*} [CommMonoid R]
    (rhs : Definition514Equation561IndependentRHS parameters ell Q)
    (term : Definition514Equation561Component rhs.classChoice → R) :
    (rhs.componentOrder.map term).prod = ∏ part, term part := by
  rw [← List.prod_toFinset term rhs.componentOrder_nodup,
    rhs.componentOrder_toFinset]

/-- The canonical decoder order and the independent stored order give the
same component product.  This consumes the C631 `List.Perm` bridge and never
strengthens it to a generally false list equality. -/
theorem definition514Equation561CanonicalDecodedOrder_product_eq_fintypeProduct
    {R : Type*} [CommMonoid R]
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (term : Definition514Equation561Component rhs.classChoice → R) :
    (((Finset.univ : Finset (Option
        (Definition514SingleRoot reconstruction.ambient.molecule
          reconstruction.ambient.previousLabels))).toList.map
        reconstruction.componentEquiv).map term).prod =
      ∏ part, term part := by
  calc
    (((Finset.univ : Finset (Option
        (Definition514SingleRoot reconstruction.ambient.molecule
          reconstruction.ambient.previousLabels))).toList.map
        reconstruction.componentEquiv).map term).prod =
      (rhs.componentOrder.map term).prod :=
        (reconstruction.componentOrder_perm.map term).prod_eq.symm
    _ = ∏ part, term part :=
      definition514Equation561ComponentOrder_product_eq_fintypeProduct
        rhs term

/-- Any commutative product of literal allocation blocks is invariant under
the exact C631 permutation relating the independent and canonical decoder
block lists.  Repeated empty blocks retain their multiplicity. -/
theorem definition514Equation561AllocationBlockProduct_eq_canonical
    {R : Type*} [CommMonoid R]
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (blockTerm : Finset ℕ → R) :
    (rhs.allocation.blocks.map blockTerm).prod =
      ((definition514CanonicalOrderedNonrootLabelAllocation
        reconstruction.ambient.molecule
        reconstruction.ambient.previousLabels).blocks.map blockTerm).prod :=
  (reconstruction.allocationBlocks_perm_canonical.map blockTerm).prod_eq

/-- The correct finite carrier at fixed component classes contains both an
ordered allocation and independent root-fixing permutations of every
realized component.  Omitting the first sigma coordinate loses precisely the
multinomial factor in (5.67). -/
abbrev Definition514Equation561AllocatedComponentPermutationCarrier
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :=
  Σ _ : Definition514Equation561AllocationCarrier rhs,
    Definition514Equation561ComponentPermutationProduct realization

/-- The corrected allocation-sigma carrier has exactly the same cardinality
as the ambient root-fixing permutation carrier of any permutation-robust
reconstruction.  This is a numerical consistency check only: the semantic
equivalence used later remains an explicit certificate. -/
theorem definition514Equation561AllocatedPermutationCarrier_card_eq_ambient
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) :
    Fintype.card
        (Definition514Equation561AllocatedComponentPermutationCarrier
          realization) =
      Fintype.card
        (NonrootLinePermutation reconstruction.ambient.molecule.1) := by
  have hambientCount :
      reconstruction.ambient.molecule.1.data.layers.nonrootLineNumber =
        rhs.ambientNonrootLabels.card := by
    calc
      reconstruction.ambient.molecule.1.data.layers.nonrootLineNumber =
          (reconstruction.ambient.molecule.1.labels.nonrootLabelSet
            reconstruction.ambient.molecule.1.data.layers).card :=
        (LineLabeling.card_nonrootLabelSet
          reconstruction.ambient.molecule.1.labels
          reconstruction.ambient.molecule.1.data.layers).symm
      _ = rhs.ambientNonrootLabels.card :=
        congrArg Finset.card reconstruction.ambientNonrootLabels_eq
  calc
    Fintype.card
        (Definition514Equation561AllocatedComponentPermutationCarrier
          realization) =
      Fintype.card (Definition514Equation561AllocationCarrier rhs) *
        Fintype.card
          (Definition514Equation561ComponentPermutationProduct
            realization) := by
        simpa only [Fintype.card_prod] using
          Fintype.card_congr
            (Equiv.sigmaEquivProd
              (Definition514Equation561AllocationCarrier rhs)
              (Definition514Equation561ComponentPermutationProduct
                realization))
    _ = Fintype.card (Definition514Equation561AllocationCarrier rhs) *
        ∏ part : Definition514Equation561Component rhs.classChoice,
          (realization.componentBlocks part).card.factorial := by
      rw [definition514Equation561ComponentPermutationProduct_card]
    _ = rhs.ambientNonrootLabels.card.factorial :=
      definition514Equation561AllocationCard_mul_realizedBlockFactorials
        realization
    _ = reconstruction.ambient.molecule.1.data.layers.nonrootLineNumber.factorial :=
      congrArg Nat.factorial hambientCount.symm
    _ = Fintype.card
        (NonrootLinePermutation reconstruction.ambient.molecule.1) :=
      (NonrootLinePermutation.card
        reconstruction.ambient.molecule.1).symm

/-- Sum over the genuine allocation layer and all independent component
orbits.  Component terms may depend on the selected allocation and remain
arbitrary within every permutation orbit. -/
noncomputable def definition514Equation561AllocationComponentOrbitSum
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (term : Definition514Equation561AllocationCarrier rhs →
      ∀ part : Definition514Equation561Component rhs.classChoice,
        Definition514Equation561RealizedComponentPermutation realization part →
          ℝ) : ℝ :=
  ∑ indexed :
      Definition514Equation561AllocatedComponentPermutationCarrier realization,
    ∏ part, term indexed.1 part (indexed.2 part)

/-- Exact two-stage finite Fubini: first expose the allocation sigma, then
factor each generally nonconstant dependent product of component orbits. -/
theorem definition514Equation561AllocationComponentOrbitSum_eq_sum_prod_sum
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (term : Definition514Equation561AllocationCarrier rhs →
      ∀ part : Definition514Equation561Component rhs.classChoice,
        Definition514Equation561RealizedComponentPermutation realization part →
          ℝ) :
    definition514Equation561AllocationComponentOrbitSum realization term =
      ∑ allocation : Definition514Equation561AllocationCarrier rhs,
        ∏ part, ∑ permutation, term allocation part permutation := by
  calc
    definition514Equation561AllocationComponentOrbitSum realization term =
        ∑ allocation : Definition514Equation561AllocationCarrier rhs,
          ∑ permutations :
              Definition514Equation561ComponentPermutationProduct realization,
            ∏ part, term allocation part (permutations part) :=
      Fintype.sum_sigma'
        (α := fun _ : Definition514Equation561AllocationCarrier rhs ↦
          Definition514Equation561ComponentPermutationProduct realization)
        (fun (allocation : Definition514Equation561AllocationCarrier rhs)
            (permutations :
              Definition514Equation561ComponentPermutationProduct realization) ↦
          ∏ part, term allocation part (permutations part))
    _ = ∑ allocation : Definition514Equation561AllocationCarrier rhs,
        ∏ part, ∑ permutation, term allocation part permutation := by
      apply Fintype.sum_congr
      intro allocation
      exact definition514Equation561ComponentOrbitProductSum_eq_prod_sum
        realization (term allocation)

/-- When the component orbit functions have already been transported to one
fixed representative family and hence no longer depend on the literal
allocation, the outer finite sum contributes exactly the allocation-carrier
cardinality. -/
theorem definition514Equation561AllocationComponentOrbitSum_independent_eq
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (term : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514Equation561RealizedComponentPermutation realization part →
        ℝ) :
    definition514Equation561AllocationComponentOrbitSum realization
        (fun _ ↦ term) =
      (Fintype.card (Definition514Equation561AllocationCarrier rhs) : ℝ) *
        definition514Equation561ComponentOrbitProductSum realization term := by
  rw [definition514Equation561AllocationComponentOrbitSum_eq_sum_prod_sum]
  rw [definition514Equation561ComponentOrbitProductSum_eq_prod_sum]
  simp

/-- Ambient-factorial normalization of the allocation-and-component orbit
sum.  The denominator is the literal ambient nonroot-label cardinality. -/
noncomputable def definition514Equation561AllocationComponentOrbitAverage
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (term : Definition514Equation561AllocationCarrier rhs →
      ∀ part : Definition514Equation561Component rhs.classChoice,
        Definition514Equation561RealizedComponentPermutation realization part →
          ℝ) : ℝ :=
  definition514Equation561AllocationComponentOrbitSum realization term /
    (rhs.ambientNonrootLabels.card.factorial : ℝ)

/-- Allocation multiplicity and the ambient factorial cancel exactly, so an
allocation-independent family has the separately normalized product average.
No orbit term is assumed constant. -/
theorem definition514Equation561AllocationComponentOrbitAverage_independent_eq
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (term : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514Equation561RealizedComponentPermutation realization part →
        ℝ) :
    definition514Equation561AllocationComponentOrbitAverage realization
        (fun _ ↦ term) =
      definition514Equation561ComponentOrbitProductAverage realization term := by
  have hfactorNat :=
    definition514Equation561AllocationCard_mul_realizedBlockFactorials
      realization
  have hfactorReal :
      (Fintype.card (Definition514Equation561AllocationCarrier rhs) : ℝ) *
          ∏ part : Definition514Equation561Component rhs.classChoice,
            ((realization.componentBlocks part).card.factorial : ℝ) =
        (rhs.ambientNonrootLabels.card.factorial : ℝ) := by
    exact_mod_cast hfactorNat
  have hambient : (rhs.ambientNonrootLabels.card.factorial : ℝ) ≠ 0 := by
    positivity
  have hcomponents :
      (∏ part : Definition514Equation561Component rhs.classChoice,
        ((realization.componentBlocks part).card.factorial : ℝ)) ≠ 0 := by
    positivity
  have hcoefficient :
      (Fintype.card (Definition514Equation561AllocationCarrier rhs) : ℝ) /
          (rhs.ambientNonrootLabels.card.factorial : ℝ) =
        1 / ∏ part : Definition514Equation561Component rhs.classChoice,
          ((realization.componentBlocks part).card.factorial : ℝ) := by
    field_simp [hambient, hcomponents]
    exact hfactorReal
  rw [definition514Equation561AllocationComponentOrbitAverage,
    definition514Equation561AllocationComponentOrbitSum_independent_eq,
    definition514Equation561ComponentOrbitProductAverage]
  calc
    ((Fintype.card (Definition514Equation561AllocationCarrier rhs) : ℝ) *
          definition514Equation561ComponentOrbitProductSum realization term) /
            (rhs.ambientNonrootLabels.card.factorial : ℝ) =
        definition514Equation561ComponentOrbitProductSum realization term *
          ((Fintype.card (Definition514Equation561AllocationCarrier rhs) : ℝ) /
            (rhs.ambientNonrootLabels.card.factorial : ℝ)) := by ring
    _ = definition514Equation561ComponentOrbitProductSum realization term *
          (1 / ∏ part : Definition514Equation561Component rhs.classChoice,
            ((realization.componentBlocks part).card.factorial : ℝ)) := by
      rw [hcoefficient]
    _ = definition514Equation561ComponentOrbitProductSum realization term /
          ∏ part : Definition514Equation561Component rhs.classChoice,
            ((realization.componentBlocks part).card.factorial : ℝ) := by ring

/-- The actual marked equation-(5.42) family, now indexed also by a literal
allocation.  Its value is allocation-independent only after the component
representatives and their marked data have been transported to the fixed
realization displayed here. -/
noncomputable def definition514Equation561ActualMarkedAllocationOrbitTerm
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization) :
    Definition514Equation561AllocationCarrier rhs →
      ∀ part : Definition514Equation561Component rhs.classChoice,
        Definition514Equation561RealizedComponentPermutation realization part →
          ℝ :=
  fun _ ↦ definition514Equation561ActualMarkedComponentOrbitTerm penrose
    realization epsilon fA cumulant roots

/-- The fixed-realization target algebra of (5.65)--(5.67) for the genuine
marked Penrose component terms: after every allocation has been transported
to the displayed realization, summing all allocations and all nonconstant
component orbits and applying the ambient factorial normalization gives the
product of component marked orbit averages.  This theorem proves the finite
coefficient/Fubini step; it does not itself construct the cross-allocation
transport, which is retained pointwise in the ambient certificate below. -/
theorem definition514Equation561ActualMarkedAllocationOrbitAverage_eq
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization) :
    definition514Equation561AllocationComponentOrbitAverage realization
        (definition514Equation561ActualMarkedAllocationOrbitTerm penrose
          realization epsilon fA cumulant roots) =
      ∏ part, definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizedMarkedComponent realization part)
        epsilon fA cumulant (roots part) := by
  change definition514Equation561AllocationComponentOrbitAverage realization
      (fun _ ↦ definition514Equation561ActualMarkedComponentOrbitTerm penrose
        realization epsilon fA cumulant roots) = _
  rw [definition514Equation561AllocationComponentOrbitAverage_independent_eq]
  exact definition514Equation561ActualMarkedComponentProductAverage_eq
    penrose realization epsilon fA cumulant roots

/-! ## Explicit conditional bridge from an assembled ambient orbit -/

/-- Exact carrier-level information still absent from an arbitrary
independent RHS.  The ambient orbit must split into an allocation sigma and
the dependent product of component orbits.  The identity laws anchor this
equivalence at the literal stored allocation and identity component
permutations.  The final law identifies every output allocation block with
the literal component block in the correspondingly relabeled ambient marked
molecule.  Thus `permutationEquiv` is supplied semantic data and is never
synthesized from the factorial cardinality theorem above. -/
structure Definition514Equation561AmbientAllocatedPermutationCertificate
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization) where
  permutationEquiv :
    NonrootLinePermutation reconstruction.ambient.molecule.1 ≃
    Definition514Equation561AllocatedComponentPermutationCarrier realization
  identity_allocation :
    (permutationEquiv
      (1 : NonrootLinePermutation reconstruction.ambient.molecule.1)).1 =
        rhs.allocation
  identity_componentPermutations :
    (permutationEquiv
      (1 : NonrootLinePermutation reconstruction.ambient.molecule.1)).2 =
      fun _ ↦ 1
  allocation_componentBlock_eq : ∀ ambientPermutation part,
    definition514Equation561AnyAllocationComponentBlock rhs
        (permutationEquiv ambientPermutation).1 part =
      definition514ActualComponentNonrootLabelSet
        (definition514MarkedRelabelByNonrootPermutation
          reconstruction.ambient ambientPermutation).molecule
        (definition514MarkedRelabelByNonrootPermutation
          reconstruction.ambient ambientPermutation).previousLabels
        ((definition514MarkedRelabelByNonrootPermutationIso
            reconstruction.ambient ambientPermutation).componentIndexEquiv
          (reconstruction.componentEquiv.symm part))

/-- The genuine marked equation-(5.42) term on the reconstructed ambient
exact-F representative and one root-fixing permutation.  Both the transported
previous-label set and its dependent cumulant remain inside the term. -/
noncomputable def definition514Equation561ReconstructedAmbientMarkedOrbitTerm
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    NonrootLinePermutation reconstruction.ambient.molecule.1 → ℝ :=
  fun permutation ↦
    definition514MarkedEquation542UncheckedPenroseWeight penrose
      (definition514MarkedRelabelByNonrootPermutation
        reconstruction.ambient permutation)
      epsilon fA
      (cumulant.value
        (definition514MarkedRelabelByNonrootPermutation
          reconstruction.ambient permutation).previousLabels)
      z

/-- Pointwise compatibility of an ambient orbit term with the allocation-
dependent product of actual component terms under the explicit carrier
equivalence.  This is not deduced from equality of sums. -/
def Definition514Equation561AmbientAllocatedOrbitTermCompatibility
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    {reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization}
    (certificate :
      Definition514Equation561AmbientAllocatedPermutationCertificate
        reconstruction)
    (ambientTerm :
      NonrootLinePermutation reconstruction.ambient.molecule.1 → ℝ)
    (componentTerm : Definition514Equation561AllocationCarrier rhs →
      ∀ part : Definition514Equation561Component rhs.classChoice,
        Definition514Equation561RealizedComponentPermutation realization part →
          ℝ) : Prop :=
  ∀ ambientPermutation,
    ambientTerm ambientPermutation =
      ∏ part,
        componentTerm (certificate.permutationEquiv ambientPermutation).1 part
          ((certificate.permutationEquiv ambientPermutation).2 part)

/-- The exact unresolved pointwise Penrose bridge for a reconstructed
ambient representative.  It identifies every genuine ambient marked
equation-(5.42) term with the product of genuine realized-component terms at
the allocation and component permutations selected by the explicit carrier
equivalence.  This proposition includes neither an aggregate equality nor an
orbit-constancy premise. -/
def Definition514Equation561ReconstructedAmbientPenroseCompatibility
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    {reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization}
    (certificate :
      Definition514Equation561AmbientAllocatedPermutationCertificate
        reconstruction)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization) : Prop :=
  Definition514Equation561AmbientAllocatedOrbitTermCompatibility certificate
    (definition514Equation561ReconstructedAmbientMarkedOrbitTerm penrose
      reconstruction epsilon fA cumulant z)
    (definition514Equation561ActualMarkedAllocationOrbitTerm penrose
      realization epsilon fA cumulant roots)

/-- Exact conditional ambient-to-allocation-and-product orbit reindexing.
The proof uses the explicit permutation equivalence and pointwise term
compatibility; it does not infer any termwise statement from an aggregate
identity. -/
theorem definition514Equation561AmbientOrbitSum_eq_allocationComponentOrbitSum
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    {reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization}
    (certificate :
      Definition514Equation561AmbientAllocatedPermutationCertificate
        reconstruction)
    (ambientTerm :
      NonrootLinePermutation reconstruction.ambient.molecule.1 → ℝ)
    (componentTerm : Definition514Equation561AllocationCarrier rhs →
      ∀ part : Definition514Equation561Component rhs.classChoice,
        Definition514Equation561RealizedComponentPermutation realization part →
          ℝ)
    (compatible :
      Definition514Equation561AmbientAllocatedOrbitTermCompatibility
      certificate ambientTerm componentTerm) :
    (∑ permutation :
        NonrootLinePermutation reconstruction.ambient.molecule.1,
        ambientTerm permutation) =
      definition514Equation561AllocationComponentOrbitSum realization
        componentTerm := by
  calc
    (∑ permutation :
        NonrootLinePermutation reconstruction.ambient.molecule.1,
        ambientTerm permutation) =
      ∑ permutation :
          NonrootLinePermutation reconstruction.ambient.molecule.1,
        ∏ part,
          componentTerm (certificate.permutationEquiv permutation).1 part
            ((certificate.permutationEquiv permutation).2 part) := by
            apply Fintype.sum_congr
            intro permutation
            exact compatible permutation
    _ = ∑ indexed :
          Definition514Equation561AllocatedComponentPermutationCarrier
            realization,
        ∏ part, componentTerm indexed.1 part (indexed.2 part) :=
      Equiv.sum_comp certificate.permutationEquiv
        (fun indexed ↦
          ∏ part, componentTerm indexed.1 part (indexed.2 part))
    _ = definition514Equation561AllocationComponentOrbitSum realization
        componentTerm := rfl

/-- Combining the explicit ambient carrier bridge with finite Fubini exposes
the allocation sum and, inside it, the product of separate nonconstant
component-orbit sums. -/
theorem definition514Equation561AmbientOrbitSum_eq_sum_allocation_prod_sums
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    {reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization}
    (certificate :
      Definition514Equation561AmbientAllocatedPermutationCertificate
        reconstruction)
    (ambientTerm :
      NonrootLinePermutation reconstruction.ambient.molecule.1 → ℝ)
    (componentTerm : Definition514Equation561AllocationCarrier rhs →
      ∀ part : Definition514Equation561Component rhs.classChoice,
        Definition514Equation561RealizedComponentPermutation realization part →
          ℝ)
    (compatible :
      Definition514Equation561AmbientAllocatedOrbitTermCompatibility
      certificate ambientTerm componentTerm) :
    (∑ permutation :
        NonrootLinePermutation reconstruction.ambient.molecule.1,
        ambientTerm permutation) =
      ∑ allocation : Definition514Equation561AllocationCarrier rhs,
        ∏ part, ∑ permutation,
          componentTerm allocation part permutation := by
  rw [definition514Equation561AmbientOrbitSum_eq_allocationComponentOrbitSum
      certificate ambientTerm componentTerm compatible,
    definition514Equation561AllocationComponentOrbitSum_eq_sum_prod_sum]

/-- Conditional actual marked (5.61) finite-orbit endpoint.  Once a genuine
assembled ambient carrier equivalence and pointwise Penrose compatibility are
supplied, its normalized complete orbit is exactly the product of the actual
component orbit averages.  The theorem retains the allocation coordinate and
does not assume any marked orbit is constant. -/
theorem definition514Equation561AmbientCompatibleOrbitAverage_eq
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    {reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization}
    (certificate :
      Definition514Equation561AmbientAllocatedPermutationCertificate
        reconstruction)
    (ambientTerm :
      NonrootLinePermutation reconstruction.ambient.molecule.1 → ℝ)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization)
    (compatible :
      Definition514Equation561AmbientAllocatedOrbitTermCompatibility
        certificate ambientTerm
          (definition514Equation561ActualMarkedAllocationOrbitTerm penrose
            realization epsilon fA cumulant roots)) :
    (∑ permutation :
        NonrootLinePermutation reconstruction.ambient.molecule.1,
        ambientTerm permutation) /
        (reconstruction.ambient.molecule.1.data.layers.nonrootLineNumber.factorial :
          ℝ) =
      ∏ part, definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizedMarkedComponent realization part)
        epsilon fA cumulant (roots part) := by
  have hambientCount :
      reconstruction.ambient.molecule.1.data.layers.nonrootLineNumber =
      rhs.ambientNonrootLabels.card := by
    calc
      reconstruction.ambient.molecule.1.data.layers.nonrootLineNumber =
          (reconstruction.ambient.molecule.1.labels.nonrootLabelSet
            reconstruction.ambient.molecule.1.data.layers).card :=
        (LineLabeling.card_nonrootLabelSet
          reconstruction.ambient.molecule.1.labels
          reconstruction.ambient.molecule.1.data.layers).symm
      _ = rhs.ambientNonrootLabels.card :=
        congrArg Finset.card reconstruction.ambientNonrootLabels_eq
  rw [definition514Equation561AmbientOrbitSum_eq_allocationComponentOrbitSum
      certificate ambientTerm
        (definition514Equation561ActualMarkedAllocationOrbitTerm penrose
          realization epsilon fA cumulant roots) compatible,
    hambientCount]
  exact definition514Equation561ActualMarkedAllocationOrbitAverage_eq
    penrose realization epsilon fA cumulant roots

/-- Conditional actual marked finite-orbit endpoint for equation (5.61).
The left side is now literally the reconstructed ambient's genuine marked
equation-(5.42) orbit average.  The two remaining hypotheses are precisely
the explicit allocation-sigma carrier equivalence and the pointwise Penrose
product compatibility; no scalar placeholder or orbit-collapse premise
remains. -/
theorem definition514Equation561ReconstructedAmbientMarkedOrbitAverage_eq
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    {realization : Definition514Equation561IndependentRHSRealization rhs}
    {reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization}
    (certificate :
      Definition514Equation561AmbientAllocatedPermutationCertificate
        reconstruction)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization)
    (compatible :
      Definition514Equation561ReconstructedAmbientPenroseCompatibility penrose
        certificate epsilon fA cumulant z roots) :
    definition514MarkedEquation542OrbitAverage penrose
        reconstruction.ambient epsilon fA cumulant z =
      ∏ part, definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizedMarkedComponent realization part)
        epsilon fA cumulant (roots part) := by
  unfold definition514MarkedEquation542OrbitAverage
  exact definition514Equation561AmbientCompatibleOrbitAverage_eq penrose
    certificate
    (definition514Equation561ReconstructedAmbientMarkedOrbitTerm penrose
      reconstruction epsilon fA cumulant z)
    epsilon fA cumulant roots compatible

/-!
The last theorem is conditional.  This module does not construct the C631
permutation-robust reconstruction, the ambient-permutation/allocation-sigma
equivalence, or its pointwise Penrose compatibility.  It also does not sum
over independent quotient classes or component sizes, exchange an infinite
series, prove the complete paper equation (5.61), or conclude Proposition
5.16.  What is closed here is the exact finite carrier, factorial cancellation
and nonconstant-orbit Fubini algebra after those semantic bridges are supplied.
-/

end

end Boltzmann.HardSphere
