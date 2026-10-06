module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma

/-!
# Exact finite label-allocation count in equation (5.67)

At fixed component non-root sizes, the paper counts the ways to split the
ambient non-root label set among the single components and the retained
component.  This module gives that statement an actual carrier.

An allocation successively chooses, in the displayed component order, a
subset of the labels still available.  The terminal equality requires that
no label remains.  Hence the carrier records disjointness and exhaustion by
construction, rather than replacing the paper allocation by a bare number.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical

noncomputable section

universe u

/-- Ordered disjoint allocation of every label, with prescribed block sizes.
The order of `componentSizes` is the order of the paper's component list. -/
def Proposition516OrderedLabelAllocation {Label : Type u} [DecidableEq Label]
    (labels : Finset Label) : List ℕ → Type u
  | [] => ULift.{u} (PLift (labels = ∅))
  | size :: sizes =>
      Σ chosen : labels.powersetCard size,
        Proposition516OrderedLabelAllocation (labels \ chosen.1) sizes

namespace Proposition516OrderedLabelAllocation

/-- The ordered list of genuine label blocks selected by an allocation. -/
def blocks {Label : Type u} [DecidableEq Label] {labels : Finset Label} :
    {componentSizes : List ℕ} →
      Proposition516OrderedLabelAllocation labels componentSizes →
        List (Finset Label)
  | [], _ => []
  | _ :: _, allocation => allocation.1.1 :: blocks allocation.2

/-- Every selected block remains inside the original ambient label set. -/
theorem block_subset_labels {Label : Type u} [DecidableEq Label]
    {labels : Finset Label} {componentSizes : List ℕ}
    (allocation : Proposition516OrderedLabelAllocation labels componentSizes)
    {block : Finset Label} (hblock : block ∈ allocation.blocks) :
    block ⊆ labels := by
  induction componentSizes generalizing labels with
  | nil => simp [blocks] at hblock
  | cons size sizes ih =>
      rcases allocation with ⟨chosen, remaining⟩
      simp only [blocks, List.mem_cons] at hblock
      rcases hblock with rfl | hblock
      · exact (Finset.mem_powersetCard.mp chosen.2).1
      · exact (ih remaining hblock).trans Finset.sdiff_subset

/-- The block-cardinality vector of an allocation is exactly the prescribed
component-size vector. -/
theorem blocks_card {Label : Type u} [DecidableEq Label]
    {labels : Finset Label} {componentSizes : List ℕ}
    (allocation : Proposition516OrderedLabelAllocation labels componentSizes) :
    allocation.blocks.map Finset.card = componentSizes := by
  induction componentSizes generalizing labels with
  | nil => rfl
  | cons size sizes ih =>
      rcases allocation with ⟨chosen, remaining⟩
      simp only [blocks, List.map_cons, List.cons.injEq]
      exact ⟨(Finset.mem_powersetCard.mp chosen.2).2, ih remaining⟩

/-- The union of all allocated blocks exhausts the ambient label set. -/
theorem blocks_union_eq {Label : Type u} [DecidableEq Label]
    {labels : Finset Label} {componentSizes : List ℕ}
    (allocation : Proposition516OrderedLabelAllocation labels componentSizes) :
    allocation.blocks.foldr (· ∪ ·) ∅ = labels := by
  induction componentSizes generalizing labels with
  | nil =>
      change ∅ = labels
      exact allocation.down.down.symm
  | cons size sizes ih =>
      rcases allocation with ⟨chosen, remaining⟩
      simp only [blocks, List.foldr_cons, ih remaining]
      exact Finset.union_sdiff_of_subset
        (Finset.mem_powersetCard.mp chosen.2).1

/-- Distinct allocated blocks are pairwise disjoint. -/
theorem blocks_pairwise_disjoint {Label : Type u} [DecidableEq Label]
    {labels : Finset Label} {componentSizes : List ℕ}
    (allocation : Proposition516OrderedLabelAllocation labels componentSizes) :
    allocation.blocks.Pairwise Disjoint := by
  induction componentSizes generalizing labels with
  | nil => simp [blocks]
  | cons size sizes ih =>
      rcases allocation with ⟨chosen, remaining⟩
      simp only [blocks, List.pairwise_cons]
      constructor
      · intro block hblock
        apply Finset.disjoint_left.mpr
        intro label hchosen hblockLabel
        have hremaining : label ∈ labels \ chosen.1 :=
          block_subset_labels remaining hblock hblockLabel
        exact (Finset.mem_sdiff.mp hremaining).2 hchosen
      · exact ih remaining

/-- The displayed block list retains all information in the recursive
allocation representation. -/
theorem blocks_injective {Label : Type u} [DecidableEq Label]
    {labels : Finset Label} {componentSizes : List ℕ} :
    Function.Injective
      (@blocks Label _ labels componentSizes) := by
  induction componentSizes generalizing labels with
  | nil =>
      intro left right _
      rcases left with ⟨⟨leftProof⟩⟩
      rcases right with ⟨⟨rightProof⟩⟩
      congr
  | cons size sizes ih =>
      intro left right heq
      rcases left with ⟨leftChosen, leftRemaining⟩
      rcases right with ⟨rightChosen, rightRemaining⟩
      change leftChosen.1 :: leftRemaining.blocks =
        rightChosen.1 :: rightRemaining.blocks at heq
      have hchosenValue : leftChosen.1 = rightChosen.1 :=
        (List.cons.inj heq).1
      have hchosen : leftChosen = rightChosen := Subtype.ext hchosenValue
      subst rightChosen
      have hremaining : leftRemaining = rightRemaining := by
        apply ih
        exact (List.cons.inj heq).2
      subst rightRemaining
      rfl

/-- Paper-facing block-family representation realized by the recursive
allocation carrier.  Membership supplies an explicit preimage allocation. -/
def RealizedBlockFamily {Label : Type u} [DecidableEq Label]
    (labels : Finset Label) (componentSizes : List ℕ) : Type u :=
  Set.range
    (@blocks Label _ labels componentSizes)

/-- Explicit equivalence bridge between the recursive implementation and
its realized list of genuine disjoint, exhaustive label blocks. -/
noncomputable def blocksEquivRealizedBlockFamily
    {Label : Type u} [DecidableEq Label]
    (labels : Finset Label) (componentSizes : List ℕ) :
    Proposition516OrderedLabelAllocation labels componentSizes ≃
      RealizedBlockFamily labels componentSizes :=
  Equiv.ofInjective
    (@blocks Label _ labels componentSizes)
    blocks_injective

end Proposition516OrderedLabelAllocation

/-- A list with no repeated component names presents the same multinomial as
the `Finset`-indexed coefficient used by the paper-facing finite algebra. -/
theorem proposition516_listMultinomial_map_eq_finsetMultinomial
    {Component : Type*} [DecidableEq Component]
    (components : List Component) (componentSize : Component → ℕ)
    (hnodup : components.Nodup) :
    (components.map componentSize).multinomial =
      Nat.multinomial components.toFinset componentSize := by
  have hsum : ∀ listed : List Component, listed.Nodup →
      (listed.map componentSize).sum =
        ∑ component ∈ listed.toFinset, componentSize component := by
    intro listed hlisted
    induction listed with
    | nil => simp
    | cons component listed ih =>
        have hlistedData := List.nodup_cons.mp hlisted
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
        rw [Finset.sum_insert (by simpa using hlistedData.1)]
        exact congrArg (componentSize component + ·) (ih hlistedData.2)
  induction components with
  | nil => simp [List.multinomial, Finsupp.multinomial]
  | cons component components ih =>
      have hdata := List.nodup_cons.mp hnodup
      rw [List.map_cons, List.multinomial_cons, List.toFinset_cons,
        Nat.multinomial_insert (by simpa using hdata.1), ih hdata.2]
      congr 2
      exact congrArg (componentSize component + ·)
        (hsum components hdata.2)

/-- The ordered allocation carrier is finite. -/
noncomputable instance proposition516OrderedLabelAllocationFintype
    {Label : Type u} [DecidableEq Label] (labels : Finset Label) :
    (sizes : List ℕ) → Fintype (Proposition516OrderedLabelAllocation labels sizes)
  | [] => by
      change Fintype (ULift.{u} (PLift (labels = ∅)))
      infer_instance
  | size :: sizes => by
      change Fintype
        (Σ chosen : labels.powersetCard size,
          Proposition516OrderedLabelAllocation (labels \ chosen.1) sizes)
      letI (chosen : labels.powersetCard size) :
          Fintype
            (Proposition516OrderedLabelAllocation
              (labels \ chosen.1) sizes) :=
        proposition516OrderedLabelAllocationFintype
          (labels \ chosen.1) sizes
      infer_instance

/-- The actual ordered allocation carrier has exactly the multinomial
cardinality asserted in the coefficient of (5.67). -/
theorem proposition516Equation567_orderedLabelAllocation_card
    {Label : Type u} [DecidableEq Label]
    (labels : Finset Label) (componentSizes : List ℕ)
    (htotal : labels.card = componentSizes.sum) :
    Fintype.card
        (Proposition516OrderedLabelAllocation labels componentSizes) =
      componentSizes.multinomial := by
  induction componentSizes generalizing labels with
  | nil =>
      have hlabels : labels = ∅ := Finset.card_eq_zero.mp (by simpa using htotal)
      subst labels
      simp [Proposition516OrderedLabelAllocation, List.multinomial,
        Finsupp.multinomial]
  | cons size sizes ih =>
      rw [List.sum_cons] at htotal
      rw [List.multinomial_cons]
      change Fintype.card
          (Σ chosen : labels.powersetCard size,
            Proposition516OrderedLabelAllocation (labels \ chosen.1) sizes) =
        (size + sizes.sum).choose size * sizes.multinomial
      rw [Fintype.card_sigma]
      have hremaining (chosen : labels.powersetCard size) :
          (labels \ chosen.1).card = sizes.sum := by
        have hchosen := (Finset.mem_powersetCard.mp chosen.2)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hchosen.1,
          hchosen.2, htotal]
        exact Nat.add_sub_cancel_left size sizes.sum
      have hcard (chosen : labels.powersetCard size) :
          Fintype.card
              (Proposition516OrderedLabelAllocation
                (labels \ chosen.1) sizes) =
            sizes.multinomial :=
        ih (labels := labels \ chosen.1) (hremaining chosen)
      simp_rw [hcard]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_powersetCard, htotal]
      exact nsmul_eq_mul _ _

/-- Fintype-indexed form used literally by equation (5.67): the actual
disjoint/exhaustive label-allocation carrier has the `Nat.multinomial`
coefficient appearing in the finite cancellation theorem. -/
theorem proposition516Equation567_labelAllocation_card_eq_multinomial
    {Label Component : Type*} [DecidableEq Label]
    [Fintype Component]
    (labels : Finset Label) (componentNonrootCount : Component → ℕ)
    (htotal : labels.card = ∑ component, componentNonrootCount component) :
    Fintype.card
        (Proposition516OrderedLabelAllocation labels
          ((Finset.univ : Finset Component).toList.map
            componentNonrootCount)) =
      Nat.multinomial Finset.univ componentNonrootCount := by
  rw [proposition516Equation567_orderedLabelAllocation_card]
  · simpa only [Finset.toList_toFinset] using
      proposition516_listMultinomial_map_eq_finsetMultinomial
        (Finset.univ : Finset Component).toList componentNonrootCount
          (Finset.nodup_toList _)
  · simpa using htotal

end

end Boltzmann.HardSphere
