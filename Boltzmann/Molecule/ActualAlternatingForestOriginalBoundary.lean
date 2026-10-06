module

public import Boltzmann.Molecule.ActualAlternatingForestPartition

/-!
# Original boundary provenance of the alternating forest blocks

Locked arXiv:2408.07818v3, printed90--94, Figure17 and Proposition9.8 part2.
The finite partition is the actual one constructed in C1684. This file
proves the missing global boundary invariant along that concrete trace.
Every descendant block is closed under ALL original children, and every
ancestor block is closed under ALL original parents. Thus the relevant
side of a block never acquires a new boundary bond from an earlier peel.

The induction keeps the exact original root endpoint and direction of any
external bond of the current residual component. A new component cannot
meet a different residual component. Its only bond into the current peel
has the endpoint derived by the actual forest attachment theorem. A bond
to any earlier carrier would have to meet the old root, which has already
been peeled. The old attachment therefore cannot reappear farther down
the recursion. The initial original bond components have no external bond.

No boundary invariant or cover is supplied as a public existence premise.
Original atom and bond IDs, unary branches and disconnected components
are preserved. The result covers atoms, not isolated empty-edge components.
It proves original ParentVia directions and directed closure, not a new
source measure, physical error replacement, or complete analytic bound.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAlternatingForestOriginalBoundary

open ActualAlternatingForestPartition
open Classical

noncomputable section

attribute [local instance] Classical.propDecidable

/-- On the original molecule, every crossing bond points out of an
ancestor block and into a descendant block. No edge has been retagged. -/
def OriginalBoundary (M : RawIncidence) (entry : Bool × Finset M.Atom) : Prop :=
  ∀ inside ∈ entry.2, ∀ outside : M.Atom, outside ∉ entry.2 → ∀ edge : M.Edge,
    M.BondBetween edge inside outside →
      if entry.1 then M.ParentVia edge inside outside else M.ParentVia edge outside inside

private def RootBoundary (M : RawIncidence) (carrier : Finset M.Atom)
    (upwards : Bool) (root : M.Atom) : Prop :=
  ∀ inside ∈ carrier, ∀ outside : M.Atom, outside ∉ carrier → ∀ edge : M.Edge,
    M.BondBetween edge inside outside → inside = root ∧
      if upwards then M.ParentVia edge inside outside else M.ParentVia edge outside inside

private theorem rooted_block_facts (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (carrier : Finset M.Atom) (connected : (M.bondSimpleGraph carrier).Preconnected)
    (upwards : Bool) (root : M.Atom) (rootMember : root ∈ carrier) :
    root ∈ rootedBlock M carrier upwards root ∧
      rootedBlock M carrier upwards root ⊆ carrier ∧
      (M.bondSimpleGraph (rootedBlock M carrier upwards root)).Preconnected := by
  cases upwards with
  | false =>
      exact ⟨M.mem_descendantsIn_self rootMember, M.descendantsIn_subset carrier root,
        (ActualForestRootedBlocks.descendantsIn_nonempty_preconnected_oneParent
          M acyclic forest carrier connected root rootMember).2.1⟩
  | true =>
      exact ⟨M.mem_ancestorsIn_self rootMember, M.ancestorsIn_subset carrier root,
        (ActualForestRootedBlocks.ancestorsIn_nonempty_preconnected_oneChild
          M acyclic forest carrier connected root rootMember).2.1⟩

private theorem current_block_original_boundary (M : RawIncidence)
    {carrier : Finset M.Atom} {upwards : Bool} {root : M.Atom}
    (boundary : RootBoundary M carrier upwards root) :
    OriginalBoundary M (upwards, rootedBlock M carrier upwards root) := by
  intro inside insideMember outside outsideNot edge bond
  by_cases outsideMember : outside ∈ carrier
  · cases upwards with
    | false =>
        exact ActualForestBlockBoundary.descendant_crossing_parentVia M carrier root
          insideMember (Finset.mem_sdiff.mpr ⟨outsideMember, outsideNot⟩) bond
    | true =>
        exact ActualForestBlockBoundary.ancestor_crossing_parentVia M carrier root
          insideMember (Finset.mem_sdiff.mpr ⟨outsideMember, outsideNot⟩) bond
  · have insideCarrier : inside ∈ carrier := by
      cases upwards with
      | false => exact M.descendantsIn_subset carrier root insideMember
      | true => exact M.ancestorsIn_subset carrier root insideMember
    exact (boundary inside insideCarrier outside outsideMember edge bond).2

private theorem next_root_original_boundary (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    {carrier : Finset M.Atom} (connected : (M.bondSimpleGraph carrier).Preconnected)
    {upwards : Bool} {root : M.Atom} (rootMember : root ∈ carrier)
    (boundary : RootBoundary M carrier upwards root)
    (roots : M.BondComponent (carrier \ rootedBlock M carrier upwards root) → M.Atom)
    (rootMembers : ∀ component,
      roots component ∈ M.toyBondComponentAtoms
        (carrier \ rootedBlock M carrier upwards root) component)
    (attachments : ∀ component,
      ∃ inside : M.AtomIn (rootedBlock M carrier upwards root), ∃ edge : M.Edge,
        if upwards then M.ParentVia edge inside.1 (roots component)
        else M.ParentVia edge (roots component) inside.1)
    (component : M.BondComponent (carrier \ rootedBlock M carrier upwards root)) :
    RootBoundary M (M.toyBondComponentAtoms
      (carrier \ rootedBlock M carrier upwards root) component) (!upwards)
      (roots component) := by
  let peeled := rootedBlock M carrier upwards root
  let residual := carrier \ peeled
  obtain ⟨rootPeeled, peeledSubset, peeledConnected⟩ :=
    rooted_block_facts M acyclic forest carrier connected upwards root rootMember
  intro inside insideMember outside outsideNot edge bond
  have insideResidual : inside ∈ residual :=
    M.toyBondComponentAtoms_subset residual component insideMember
  have insideCarrier : inside ∈ carrier := (Finset.mem_sdiff.mp insideResidual).1
  by_cases outsideCarrier : outside ∈ carrier
  · by_cases outsidePeeled : outside ∈ peeled
    · obtain ⟨oldInside, oldEdge, oldDirection⟩ := attachments component
      have oldBond : M.BondBetween oldEdge oldInside.1 (roots component) := by
        cases upwards with
        | false => exact Or.inr oldDirection
        | true => exact Or.inl oldDirection
      have rootResidual : roots component ∈ residual :=
        M.toyBondComponentAtoms_subset residual component (rootMembers component)
      let insideAtom : M.AtomIn residual := ⟨inside, insideResidual⟩
      let rootAtom : M.AtomIn residual := ⟨roots component, rootResidual⟩
      have sameComponent : M.SameBondComponentWithin residual insideAtom rootAtom :=
        (M.bondComponentMk_eq_iff residual insideAtom rootAtom).mp
          (((M.toy_mem_bondComponentAtoms residual component insideAtom).mp insideMember).trans
            ((M.toy_mem_bondComponentAtoms residual component rootAtom).mp
              (rootMembers component)).symm)
      have equalEndpoints := ActualForestSingleAttachment.attachment_bonds_eq
        M forest peeledSubset peeledConnected ⟨outside, outsidePeeled⟩ oldInside
        insideAtom rootAtom edge oldEdge (M.bondBetween_symm bond) oldBond sameComponent
      have insideEqual : inside = roots component :=
        congrArg Subtype.val equalEndpoints.2.1
      refine ⟨insideEqual, ?_⟩
      cases upwards with
      | false =>
          exact ActualForestBlockBoundary.descendant_crossing_parentVia M carrier root
            outsidePeeled insideResidual (M.bondBetween_symm bond)
      | true =>
          exact ActualForestBlockBoundary.ancestor_crossing_parentVia M carrier root
            outsidePeeled insideResidual (M.bondBetween_symm bond)
    · have outsideResidual : outside ∈ residual :=
        Finset.mem_sdiff.mpr ⟨outsideCarrier, outsidePeeled⟩
      exact False.elim (outsideNot
        (M.toyBondComponentAtoms_closed residual component insideMember outsideResidual
          (M.bondAdjacent_of_bondBetween bond)))
  · have insideEqual : inside = root :=
      (boundary inside insideCarrier outside outsideCarrier edge bond).1
    have insidePeeled : inside ∈ peeled := insideEqual.symm ▸ rootPeeled
    exact False.elim ((Finset.mem_sdiff.mp insideResidual).2 insidePeeled)

private theorem trace_original_boundary (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    {carrier : Finset M.Atom} {upwards : Bool} {root : M.Atom}
    {pieces : Finset (Bool × Finset M.Atom)}
    (trace : Peeling M carrier upwards root pieces) :
    (M.bondSimpleGraph carrier).Preconnected → RootBoundary M carrier upwards root →
      ∀ entry ∈ pieces, OriginalBoundary M entry := by
  induction trace with
  | @step carrier upwards root rootMember roots branches rootMembers attachments
      _absorbed _children inductionHypothesis =>
      intro connected boundary entry member
      rcases Finset.mem_insert.mp member with rfl | inBranches
      · exact current_block_original_boundary M boundary
      · obtain ⟨component, _, belongs⟩ := Finset.mem_biUnion.mp inBranches
        exact inductionHypothesis component
          (M.toyBondComponentAtoms_preconnected _ component)
          (next_root_original_boundary M acyclic forest connected rootMember boundary
            roots rootMembers attachments component) entry belongs

/-- A trace starting in an ORIGINAL bond component inherits no outside
attachment premise: component closure supplies the initial invariant.
Every block in that trace therefore has the original crossing orientation. -/
theorem peeling_component_original_boundary (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (component : M.BondComponent (Finset.univ : Finset M.Atom))
    {upwards : Bool} {root : M.Atom} {pieces : Finset (Bool × Finset M.Atom)}
    (trace : Peeling M (M.toyBondComponentAtoms Finset.univ component)
      upwards root pieces) :
    ∀ entry ∈ pieces, OriginalBoundary M entry := by
  apply trace_original_boundary M acyclic forest trace
    (M.toyBondComponentAtoms_preconnected Finset.univ component)
  intro inside insideMember outside outsideNot edge bond
  exact False.elim (outsideNot
    (M.toyBondComponentAtoms_closed Finset.univ component insideMember
      (Finset.mem_univ outside) (M.bondAdjacent_of_bondBetween bond)))

/-- Figure17's actual atom partition has no artificial boundary on its
controlled side. In particular downward blocks contain every original
child and upward blocks every original parent of each of their atoms.
Disconnected original components are handled separately; no isolated
empty edge is counted as an atom block. -/
theorem exists_partition_with_original_boundary (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle) :
    ∃ pieces : Finset (Bool × Finset M.Atom),
      pieces.biUnion Prod.snd = Finset.univ ∧
      Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset M.Atom)) Prod.snd ∧
      ∀ entry ∈ pieces, BlockProperties M entry ∧ OriginalBoundary M entry ∧
        if entry.1 then
          ∀ child ∈ entry.2, ∀ parent : M.Atom, M.Parent parent child → parent ∈ entry.2
        else
          ∀ parent ∈ entry.2, ∀ child : M.Atom, M.Parent parent child → child ∈ entry.2 := by
  obtain ⟨pieces, cover, disjoint, properties, families, familyUnion, traces⟩ :=
    exists_forest_alternating_partition M acyclic forest Finset.univ
  refine ⟨pieces, cover, disjoint, ?_⟩
  intro entry member
  have boundary : OriginalBoundary M entry := by
    rw [familyUnion] at member
    obtain ⟨component, _, belongs⟩ := Finset.mem_biUnion.mp member
    obtain ⟨root, _rootMember, trace⟩ := traces component
    exact peeling_component_original_boundary M acyclic forest component trace entry belongs
  refine ⟨properties entry member, boundary, ?_⟩
  rcases entry with ⟨upwards, block⟩
  cases upwards with
  | false =>
      intro parent parentMember child parentRelation
      by_contra childNot
      obtain ⟨edge, via⟩ := parentRelation
      have reverse : M.ParentVia edge child parent :=
        boundary parent parentMember child childNot edge (Or.inl via)
      exact acyclic.precedes_asymm (M.precedes_of_parent ⟨edge, via⟩)
        (M.precedes_of_parent ⟨edge, reverse⟩)
  | true =>
      intro child childMember parent parentRelation
      by_contra parentNot
      obtain ⟨edge, via⟩ := parentRelation
      have reverse : M.ParentVia edge child parent :=
        boundary child childMember parent parentNot edge (Or.inr via)
      exact acyclic.precedes_asymm (M.precedes_of_parent ⟨edge, via⟩)
        (M.precedes_of_parent ⟨edge, reverse⟩)

end

end Boltzmann.Molecule.ActualAlternatingForestOriginalBoundary
