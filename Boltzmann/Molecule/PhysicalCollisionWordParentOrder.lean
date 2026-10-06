module

public import Boltzmann.Molecule.PhysicalCollisionWordEdgePorts

/-!
# Actual parent order of a physical collision-word incidence

Locked source: arXiv:2408.07818v3, Definition 3.1(1c), (5b) and
Definition 3.5, printed pages 25--27. A parent uses the shared bond as
its bottom edge, and its child uses that SAME edge as its top edge.
The literal gap ranks therefore satisfy rank(child)+1=rank(parent).
The exact participating-event rank theorem gives the strict inequality
between their original word positions, in the source's parent direction.

This applies to every actual ParentVia witness, not merely to a chosen
traversal. Transitive parent paths strictly decrease the same index and
cannot return to their starting atom. No path certificate, layers, event
times, trajectory, or externally supplied ordering is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

variable {N : ℕ}
variable (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})

/-- Every original parent bond decodes to the SAME physical gap on the
parent's bottom side and child's top side, with the exact consecutive ranks. -/
theorem physicalCollisionWordRawIncidence_parentVia_gapReader
    (edge : (physicalCollisionWordRawIncidence word).Edge)
    (parent child : (physicalCollisionWordRawIncidence word).Atom)
    (via : (physicalCollisionWordRawIncidence word).ParentVia edge parent child) :
    let parentIndex := (physicalCollisionWordAtomEquivIdentity word).symm parent
    let childIndex := (physicalCollisionWordAtomEquivIdentity word).symm child
    ∃ parentSlot childSlot : Bool,
      physicalCollisionWordPortEdge word (parentIndex, parentSlot, .bottom) =
          (physicalCollisionWordEdgeEquivIdentity word).symm edge ∧
        physicalCollisionWordPortEdge word (childIndex, childSlot, .top) =
          (physicalCollisionWordEdgeEquivIdentity word).symm edge ∧
        physicalCollisionWordParticipant word parentIndex parentSlot =
          physicalCollisionWordParticipant word childIndex childSlot ∧
        physicalCollisionWordRank word childIndex childSlot + 1 =
          physicalCollisionWordRank word parentIndex parentSlot := by
  obtain ⟨parentIndex, rfl⟩ := (physicalCollisionWordAtomEquivIdentity word).surjective parent
  obtain ⟨childIndex, rfl⟩ := (physicalCollisionWordAtomEquivIdentity word).surjective child
  simp only [Equiv.symm_apply_apply]
  rcases (physicalCollisionWordRawIncidence word).exists_ports_of_parentVia via with
    ⟨bottomPort, topPort, bottomAtom, bottomSide, bottomEdge, topAtom, topSide, topEdge⟩
  obtain ⟨⟨bottomEvent, bottomSlot, bottomLocalSide⟩, rfl⟩ :=
    (physicalCollisionWordPortEquivIdentity word).surjective bottomPort
  obtain ⟨⟨topEvent, topSlot, topLocalSide⟩, rfl⟩ :=
    (physicalCollisionWordPortEquivIdentity word).surjective topPort
  rw [physicalCollisionWordRawIncidence_portAtom_naming] at bottomAtom topAtom
  have bottomEventEq := (physicalCollisionWordAtomEquivIdentity word).injective bottomAtom
  have topEventEq := (physicalCollisionWordAtomEquivIdentity word).injective topAtom
  dsimp only at bottomEventEq topEventEq
  subst bottomEvent
  subst topEvent
  rw [physicalCollisionWordRawIncidence_portSide_naming] at bottomSide topSide
  dsimp only at bottomSide topSide
  subst bottomLocalSide
  subst topLocalSide
  rw [physicalCollisionWordRawIncidence_portEdge_naming] at bottomEdge topEdge
  have bottomGap : physicalCollisionWordPortEdge word (parentIndex, bottomSlot, .bottom) =
      (physicalCollisionWordEdgeEquivIdentity word).symm edge := by
    have mapped := congrArg (physicalCollisionWordEdgeEquivIdentity word).symm bottomEdge
    simpa only [Equiv.symm_apply_apply] using mapped
  have topGap : physicalCollisionWordPortEdge word (childIndex, topSlot, .top) =
      (physicalCollisionWordEdgeEquivIdentity word).symm edge := by
    have mapped := congrArg (physicalCollisionWordEdgeEquivIdentity word).symm topEdge
    simpa only [Equiv.symm_apply_apply] using mapped
  have sameGap := bottomGap.trans topGap.symm
  have owner : physicalCollisionWordParticipant word parentIndex bottomSlot =
      physicalCollisionWordParticipant word childIndex topSlot := congrArg Sigma.fst sameGap
  have ranks := congrArg (fun gap : PhysicalCollisionWordEdge word => gap.2.val) sameGap
  dsimp only [physicalCollisionWordPortEdge] at ranks
  refine ⟨bottomSlot, topSlot, bottomGap, topGap, owner, ?_⟩
  omega

/-- The original child's event index is strictly smaller than the parent's
for ANY actual ParentVia witness. -/
theorem physicalCollisionWordRawIncidence_eventIndex_lt_of_parentVia
    (edge : (physicalCollisionWordRawIncidence word).Edge)
    (parent child : (physicalCollisionWordRawIncidence word).Atom)
    (via : (physicalCollisionWordRawIncidence word).ParentVia edge parent child) :
    (physicalCollisionWordAtomEquivIdentity word).symm child <
      (physicalCollisionWordAtomEquivIdentity word).symm parent := by
  let parentIndex := (physicalCollisionWordAtomEquivIdentity word).symm parent
  let childIndex := (physicalCollisionWordAtomEquivIdentity word).symm child
  rcases physicalCollisionWordRawIncidence_parentVia_gapReader word edge parent child via with
    ⟨parentSlot, childSlot, _, _, owner, consecutive⟩
  have sameOwner : physicalCollisionWordParticipant word parentIndex parentSlot =
      physicalCollisionWordParticipant word childIndex childSlot := owner
  have consecutiveRanks : physicalCollisionWordRank word childIndex childSlot + 1 =
      physicalCollisionWordRank word parentIndex parentSlot := consecutive
  have parentMember : parentIndex ∈ physicalCollisionWordTouches word
      (physicalCollisionWordParticipant word parentIndex parentSlot) := by
    cases parentSlot <;> simp [physicalCollisionWordTouches]
  have childMember : childIndex ∈ physicalCollisionWordTouches word
      (physicalCollisionWordParticipant word parentIndex parentSlot) := by
    rw [sameOwner]
    cases childSlot <;> simp [physicalCollisionWordTouches]
  have rankLt : physicalCollisionWordRank word childIndex childSlot <
      physicalCollisionWordRank word parentIndex parentSlot := by omega
  unfold physicalCollisionWordRank at rankLt
  rw [← sameOwner] at rankLt
  exact (finiteTouchRank_lt_iff
    (physicalCollisionWordTouches word (physicalCollisionWordParticipant word parentIndex parentSlot))
    childIndex parentIndex childMember parentMember).mp rankLt

/-- The original Parent relation, including every possible bond witness,
strictly decreases the same list-position index. -/
theorem physicalCollisionWordRawIncidence_eventIndex_lt_of_parent
    (parent child : (physicalCollisionWordRawIncidence word).Atom)
    (related : (physicalCollisionWordRawIncidence word).Parent parent child) :
    (physicalCollisionWordAtomEquivIdentity word).symm child <
      (physicalCollisionWordAtomEquivIdentity word).symm parent := by
  rcases related with ⟨edge, via⟩
  exact physicalCollisionWordRawIncidence_eventIndex_lt_of_parentVia word edge parent child via

/-- Every nonempty original parent chain strictly decreases the literal
event index, with no finite-path or global acyclicity assumption. -/
theorem physicalCollisionWordRawIncidence_eventIndex_lt_of_transGen_parent
    (parent child : (physicalCollisionWordRawIncidence word).Atom)
    (chain : Relation.TransGen (physicalCollisionWordRawIncidence word).Parent parent child) :
    (physicalCollisionWordAtomEquivIdentity word).symm child <
      (physicalCollisionWordAtomEquivIdentity word).symm parent := by
  induction chain using Relation.TransGen.trans_induction_on with
  | single step => exact physicalCollisionWordRawIncidence_eventIndex_lt_of_parent word _ _ step
  | trans _ _ first second => exact lt_trans second first

/-- Definition 3.1(5b)'s actual no-return property is derived for the
constructed raw incidence, including empty words and untouched particles. -/
theorem physicalCollisionWordRawIncidence_parentAcyclic :
    (physicalCollisionWordRawIncidence word).ParentAcyclic := by
  intro atom loop
  exact (lt_irrefl ((physicalCollisionWordAtomEquivIdentity word).symm atom))
    (physicalCollisionWordRawIncidence_eventIndex_lt_of_transGen_parent word atom atom loop)

end

end Boltzmann.Molecule
