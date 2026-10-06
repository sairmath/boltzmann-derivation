module

public import Boltzmann.Molecule.Definition814ActualMaskedBranchRemainder
public import Boltzmann.Molecule.Definition73AtomLinearization
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Actual consumed branches grouped by the original atom schedule

Locked source: Definition 7.3 (7.4), printed pages 64--67, and
Proposition 8.14 (8.5)--(8.6), printed pages 72--74. The complete relevant
context was read. One O atom has TWO serial vector coordinates but only
ONE radial-time factor and ONE incoming-flux factor.

The already constructed actual mask is reindexed by the exact original
atom schedule, preserving false = first and true = second. Every original
affected-chain neighbor occurs exactly once as an (index, branch) pair.
Grouping by schedule index permits both branches at one atom; it does not
mistakenly make the atom map injective. The grouped cardinality and product
identities retain each branch once, while separate atom weights occur once
per original atom, including when both of its branches are consumed.

This is a finite-carrier/factor-count bridge for a subsequent genuine
history-kernel construction. It neither defines that construction nor
reorders dependent radial measures or proves a full source/cut identity.
No atom kind, dimension, radius, nonempty carrier or positive mass premise
is added to the actual mask or schedule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ConsumedMaskScheduleGrouping

open Classical ActualMaskedBranchRemainder
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.OriginalChainBranchResidual
open scoped BigOperators

noncomputable section

variable {M : RawIncidence}
variable (schedule : M.Definition73AtomLinearization)
variable (hpath : M.LinePathWellFormed)
variable (presentations : M.Definition73AtomBranchPresentationFamily)
variable (selection : Finset M.Atom)

/-- Actual schedule occurrences of the derived consumed mask. The branch
coordinate is retained; two different branches may have the SAME index. -/
abbrev ScheduledConsumed :=
  {coordinate : Fin M.atomCount × Bool //
    (schedule.atomAt coordinate.1, coordinate.2) ∈
      actualConsumedMask hpath presentations selection}

/-- The exact inverse schedule, restricted to the actual printed mask.
Neither direction forgets the original atom or serial branch identity. -/
def consumedScheduleEquiv :
    {coordinate : M.Atom × Bool //
      coordinate ∈ consumedBranches hpath presentations selection} ≃
        ScheduledConsumed schedule hpath presentations selection where
  toFun coordinate :=
    ⟨(schedule.indexOf coordinate.val.1, coordinate.val.2), by
      simpa only [schedule.atomAt_indexOf] using
        (mem_actualConsumedMask hpath presentations selection coordinate.val).mpr
          coordinate.property⟩
  invFun coordinate :=
    ⟨(schedule.atomAt coordinate.val.1, coordinate.val.2),
      (mem_actualConsumedMask hpath presentations selection _).mp coordinate.property⟩
  left_inv coordinate := by
    apply Subtype.ext
    exact Prod.ext (schedule.atomAt_indexOf coordinate.val.1) rfl
  right_inv coordinate := by
    apply Subtype.ext
    exact Prod.ext (schedule.indexOf_atomAt coordinate.val.1) rfl

/-- Every real internal-chain occurrence has precisely one actual schedule
index AND branch. Injectivity was proved on these pairs, not on atoms alone. -/
def affectedNeighborScheduleEquiv :
    AffectedNeighbor hpath selection ≃
      ScheduledConsumed schedule hpath presentations selection :=
  (affectedNeighborEquivConsumed hpath presentations selection).trans
    (consumedScheduleEquiv schedule hpath presentations selection)

theorem affectedNeighborScheduleEquiv_coordinate
    (neighbor : AffectedNeighbor hpath selection) :
    (affectedNeighborScheduleEquiv schedule hpath presentations selection neighbor).val =
      (schedule.indexOf (affectedNeighborCoordinate hpath presentations selection neighbor).1,
        (affectedNeighborCoordinate hpath presentations selection neighbor).2) := rfl

/-- Recover the exact original atom-and-branch coordinate, not merely its
kind or the number of occurrences at the same atom. -/
theorem affectedNeighborScheduleEquiv_originalCoordinate
    (neighbor : AffectedNeighbor hpath selection) :
    (schedule.atomAt
        (affectedNeighborScheduleEquiv schedule hpath presentations selection neighbor).val.1,
      (affectedNeighborScheduleEquiv schedule hpath presentations selection neighbor).val.2) =
        affectedNeighborCoordinate hpath presentations selection neighbor := by
  rw [affectedNeighborScheduleEquiv_coordinate]
  exact Prod.ext (schedule.atomAt_indexOf _) rfl

/-- The actual branches consumed at ONE original atom step. This is a
subset of the two serial branches, not a list of repeated atom steps. -/
def branchesAtIndex (index : Fin M.atomCount) : Finset Bool :=
  Finset.univ.filter (fun branch =>
    (schedule.atomAt index, branch) ∈ actualConsumedMask hpath presentations selection)

theorem mem_branchesAtIndex (index : Fin M.atomCount) (branch : Bool) :
    branch ∈ branchesAtIndex schedule hpath presentations selection index ↔
      (schedule.atomAt index, branch) ∈ actualConsumedMask hpath presentations selection := by
  simp [branchesAtIndex]

/-- Reindex the actual occurrence subtype by atom first, branch second. -/
def scheduledConsumedGroupingEquiv :
    ScheduledConsumed schedule hpath presentations selection ≃
      Σ index : Fin M.atomCount,
        {branch : Bool // branch ∈ branchesAtIndex schedule hpath presentations selection index} where
  toFun coordinate :=
    ⟨coordinate.val.1, ⟨coordinate.val.2,
      (mem_branchesAtIndex schedule hpath presentations selection _ _).mpr
        coordinate.property⟩⟩
  invFun grouped :=
    ⟨(grouped.1, grouped.2.val),
      (mem_branchesAtIndex schedule hpath presentations selection _ _).mp grouped.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The full exact bridge from original affected-chain neighbors to the
per-atom grouped schedule carrier. Empty fibers and empty total masks stay. -/
def affectedNeighborGroupedEquiv :
    AffectedNeighbor hpath selection ≃
      Σ index : Fin M.atomCount,
        {branch : Bool // branch ∈ branchesAtIndex schedule hpath presentations selection index} :=
  (affectedNeighborScheduleEquiv schedule hpath presentations selection).trans
    (scheduledConsumedGroupingEquiv schedule hpath presentations selection)

theorem affectedNeighborGroupedEquiv_originalCoordinate
    (neighbor : AffectedNeighbor hpath selection) :
    (schedule.atomAt
        (affectedNeighborGroupedEquiv schedule hpath presentations selection neighbor).1,
      (affectedNeighborGroupedEquiv schedule hpath presentations selection neighbor).2.val) =
        affectedNeighborCoordinate hpath presentations selection neighbor :=
  affectedNeighborScheduleEquiv_originalCoordinate
    schedule hpath presentations selection neighbor

/-- A touched schedule step is genuinely O, derived from the actual mask.
No such assertion is made about untouched atoms. -/
theorem kind_of_mem_branchesAtIndex (index : Fin M.atomCount) (branch : Bool)
    (member : branch ∈ branchesAtIndex schedule hpath presentations selection index) :
    M.atomKind (schedule.atomAt index) = .O :=
  (consumedBranches_spec hpath presentations selection
    ((mem_actualConsumedMask hpath presentations selection _).mp
      ((mem_branchesAtIndex schedule hpath presentations selection index branch).mp member))).1

/-- An original C atom consumes no vector-copy coordinate. -/
theorem branchesAtIndex_eq_empty_of_C (index : Fin M.atomCount)
    (kind : M.atomKind (schedule.atomAt index) = .C) :
    branchesAtIndex schedule hpath presentations selection index = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro branch member
  have overlap := kind_of_mem_branchesAtIndex
    schedule hpath presentations selection index branch member
  rw [kind] at overlap
  cases overlap

/-- At most two actual vector-copy factors belong to one O step. This
bound does not say the radial-time or flux factor should occur twice. -/
theorem card_branchesAtIndex_le_two (index : Fin M.atomCount) :
    (branchesAtIndex schedule hpath presentations selection index).card ≤ 2 := by
  simpa only [Fintype.card_bool] using
    (Finset.card_le_univ (branchesAtIndex schedule hpath presentations selection index))

/-- Both branches are kept as distinct factors when they are both present. -/
theorem branchesAtIndex_eq_univ_iff (index : Fin M.atomCount) :
    branchesAtIndex schedule hpath presentations selection index = Finset.univ ↔
      (schedule.atomAt index, false) ∈ actualConsumedMask hpath presentations selection ∧
      (schedule.atomAt index, true) ∈ actualConsumedMask hpath presentations selection := by
  constructor
  · intro all
    constructor
    · apply (mem_branchesAtIndex schedule hpath presentations selection index false).mp
      rw [all]
      exact Finset.mem_univ false
    · apply (mem_branchesAtIndex schedule hpath presentations selection index true).mp
      rw [all]
      exact Finset.mem_univ true
  · rintro ⟨first, second⟩
    apply Finset.eq_univ_of_forall
    intro branch
    apply (mem_branchesAtIndex schedule hpath presentations selection index branch).mpr
    cases branch
    · exact first
    · exact second

/-- The sum of actual per-atom vector-factor counts is exactly the original
internal-neighbor count, with no duplicated or omitted branch. -/
theorem sum_card_branchesAtIndex :
    (∑ index : Fin M.atomCount,
      (branchesAtIndex schedule hpath presentations selection index).card) =
        (actualConsumedMask hpath presentations selection).card := by
  have cardinality := Fintype.card_congr
    (affectedNeighborGroupedEquiv schedule hpath presentations selection)
  have originalCount := card_actualConsumedMask hpath presentations selection
  rw [originalCount]
  simpa only [AffectedNeighbor, Neighbor, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_coe] using cardinality.symm

variable {R : Type*} [CommMonoid R]

/-- Group the genuine vector-copy factors by actual atom, retaining the
literal original branch arguments. This is an exact finite product law. -/
theorem prod_neighbors_eq_grouped (factor : M.Atom × Bool → R) :
    (∏ neighbor : AffectedNeighbor hpath selection,
      factor (affectedNeighborCoordinate hpath presentations selection neighbor)) =
        ∏ index : Fin M.atomCount,
          ∏ branch ∈ branchesAtIndex schedule hpath presentations selection index,
            factor (schedule.atomAt index, branch) := by
  let equiv := affectedNeighborGroupedEquiv schedule hpath presentations selection
  let groupedFactor := fun grouped :
      (Σ index : Fin M.atomCount,
        {branch : Bool // branch ∈ branchesAtIndex schedule hpath presentations selection index}) =>
      factor (schedule.atomAt grouped.1, grouped.2.val)
  calc
    _ = ∏ neighbor : AffectedNeighbor hpath selection, groupedFactor (equiv neighbor) := by
      apply Finset.prod_congr rfl
      intro neighbor _
      exact congrArg factor
        (affectedNeighborGroupedEquiv_originalCoordinate
          schedule hpath presentations selection neighbor).symm
    _ = ∏ grouped, groupedFactor grouped := equiv.prod_comp groupedFactor
    _ = _ := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro index _
      exact Finset.prod_coe_sort _ (fun branch => factor (schedule.atomAt index, branch))

/-- Exact mask product without an implicit multiplicity convention. -/
theorem prod_mask_eq_grouped (factor : M.Atom × Bool → R) :
    (∏ coordinate ∈ actualConsumedMask hpath presentations selection, factor coordinate) =
      ∏ index : Fin M.atomCount,
        ∏ branch ∈ branchesAtIndex schedule hpath presentations selection index,
          factor (schedule.atomAt index, branch) := by
  rw [actualConsumedMask, Finset.prod_image]
  · exact prod_neighbors_eq_grouped schedule hpath presentations selection factor
  · intro first _ second _ same
    exact affectedNeighborCoordinate_injective hpath presentations selection same

/-- Each original atom's radial/flux weight occurs ONCE, outside its group
of zero, one or two vector-copy factors. In particular double consumption
does not square that atom's weight. All original atoms remain in the product. -/
theorem grouped_product_single_atom_weight
    (atomWeight : M.Atom → R) (branchFactor : M.Atom × Bool → R) :
    (∏ index : Fin M.atomCount,
      atomWeight (schedule.atomAt index) *
        ∏ branch ∈ branchesAtIndex schedule hpath presentations selection index,
          branchFactor (schedule.atomAt index, branch)) =
      (∏ atom : M.Atom, atomWeight atom) *
        ∏ coordinate ∈ actualConsumedMask hpath presentations selection,
          branchFactor coordinate := by
  rw [Finset.prod_mul_distrib, schedule.atomAt.prod_comp,
    prod_mask_eq_grouped schedule hpath presentations selection branchFactor]

end

end Boltzmann.Molecule.ConsumedMaskScheduleGrouping
