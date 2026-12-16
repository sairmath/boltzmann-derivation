module

public import Boltzmann.Molecule.ActualForestSingleAttachment
public import Boltzmann.Molecule.Cutting.ToyRelativeSelection
public import Boltzmann.Molecule.Cutting.ToyThreeCompPotentialCarriers
public import Boltzmann.Molecule.Cutting.Down

/-!
# Original oriented boundaries in the alternating forest peel

Locked arXiv:2408.07818v3, printed90--93, Proposition9.8 proof part2,
Figure17. A descendant block has no crossing bond directed from the
block into its surviving complement. Thus a new attachment at the
surviving endpoint uses its ORIGINAL bottom port. The ancestor case is
dual and uses the surviving endpoint's original top port. These facts
concern actual `ParentVia` and the original bond ID, not a new edge tag.

For each actual residual component after removing a nonempty connected
block, C1681 derives a unique attachment triple. Its surviving endpoint
is chosen as the next root. Removing ANY set containing this root then
leaves no bond from this component's survivors back to the old block.
In particular this applies to both `ancestorsIn` and `descendantsIn`,
which contain their root. Hence the opposite rooted peel absorbs the
old attachment; it is not inherited by a later surviving component.

No C-kind, fixed-end, global parent uniqueness, or attachment-uniqueness
premise is introduced. No molecule or port is modified. Unary branches
are retained; original isolated empty edges remain unchanged and cannot
occur in a `ParentVia` witness. The finite alternating partition and its
global boundary invariant still have to be constructed; this file proves
the concrete local direction and inherited-attachment discharge steps.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestBlockBoundary

/-- A bond crossing out of a surviving descendant block has its bottom
port at the surviving outside atom and its top port inside the block. -/
theorem descendant_crossing_parentVia
    (M : RawIncidence) (carrier : Finset M.Atom) (root : M.Atom)
    {inside outside : M.Atom} {edge : M.Edge}
    (insideMember : inside ∈ M.descendantsIn carrier root)
    (outsideMember : outside ∈ carrier \ M.descendantsIn carrier root)
    (bond : M.BondBetween edge inside outside) :
    M.ParentVia edge outside inside := by
  rcases bond with forward | backward
  · exact False.elim ((Finset.mem_sdiff.mp outsideMember).2
      ((M.toy_descendantsIn_noBottom carrier root).2 inside insideMember outside
        (Finset.mem_sdiff.mp outsideMember).1 ⟨edge, forward⟩))
  · exact backward

/-- A bond crossing out of a surviving ancestor block has its top port
at the surviving outside atom and its bottom port inside the block. -/
theorem ancestor_crossing_parentVia
    (M : RawIncidence) (carrier : Finset M.Atom) (root : M.Atom)
    {inside outside : M.Atom} {edge : M.Edge}
    (insideMember : inside ∈ M.ancestorsIn carrier root)
    (outsideMember : outside ∈ carrier \ M.ancestorsIn carrier root)
    (bond : M.BondBetween edge inside outside) :
    M.ParentVia edge inside outside := by
  rcases bond with forward | backward
  · exact forward
  · apply False.elim
    apply (Finset.mem_sdiff.mp outsideMember).2
    apply (M.mem_ancestorsIn carrier root outside).mpr
    refine ⟨(Finset.mem_sdiff.mp outsideMember).1, Or.inr ?_⟩
    rcases ((M.mem_ancestorsIn carrier root inside).mp insideMember).2 with equal | chain
    · rw [← equal]
      exact M.precedes_of_parent ⟨edge, backward⟩
    · exact Relation.TransGen.head ⟨edge, backward⟩ chain

/-- The attachment root is derived from the actual component. Once a
peel removes that root, no original bond from the remaining part of this
component goes back to the old peeled block. Specialize `removed` to the
ancestor or descendant block at this root for the alternating step. -/
theorem exists_root_absorbing_inherited_attachment
    (M : RawIncidence) (forest : M.NoBondCycle)
    {carrier peeled : Finset M.Atom} (subset : peeled ⊆ carrier)
    (nonemptyPeeled : peeled.Nonempty)
    (connectedCarrier : (M.bondSimpleGraph carrier).Preconnected)
    (connectedPeeled : (M.bondSimpleGraph peeled).Preconnected)
    (component : M.BondComponent (carrier \ peeled)) :
    let residual := M.toyBondComponentAtoms (carrier \ peeled) component
    ∃ root ∈ residual,
      (∃ inside : M.AtomIn peeled, ∃ edge : M.Edge, M.BondBetween edge inside.1 root) ∧
      ∀ removed : Finset M.Atom, root ∈ removed →
        ∀ outside ∈ residual \ removed, ∀ inside : M.AtomIn peeled, ∀ edge : M.Edge,
          ¬ M.BondBetween edge inside.1 outside := by
  classical
  let residual := M.toyBondComponentAtoms (carrier \ peeled) component
  obtain ⟨⟨oldEdge, oldInside, root⟩, ⟨oldBond, rootComponent⟩, unique⟩ :=
    ActualForestSingleAttachment.existsUnique_attachment_to_residual_component
      M forest subset nonemptyPeeled connectedCarrier connectedPeeled component
  have rootMember : root.1 ∈ residual :=
    (M.toy_mem_bondComponentAtoms (carrier \ peeled) component root).mpr rootComponent
  refine ⟨root.1, rootMember, ⟨oldInside, oldEdge, oldBond⟩, ?_⟩
  intro removed rootRemoved outside outsideMember inside edge bond
  have outsideInResidual : outside ∈ residual := (Finset.mem_sdiff.mp outsideMember).1
  have outsideInCarrier : outside ∈ carrier \ peeled :=
    M.toyBondComponentAtoms_subset (carrier \ peeled) component outsideInResidual
  let outsideAtom : M.AtomIn (carrier \ peeled) := ⟨outside, outsideInCarrier⟩
  have outsideComponent : M.atomBondComponent (carrier \ peeled) outsideAtom = component :=
    (M.toy_mem_bondComponentAtoms (carrier \ peeled) component outsideAtom).mp outsideInResidual
  have equal := unique (edge, inside, outsideAtom) ⟨bond, outsideComponent⟩
  have outsideEqual : outside = root.1 :=
    congrArg (fun attachment : M.Edge × M.AtomIn peeled × M.AtomIn (carrier \ peeled) =>
      attachment.2.2.1) equal
  apply (Finset.mem_sdiff.mp outsideMember).2
  rw [outsideEqual]
  exact rootRemoved

end Boltzmann.Molecule.ActualForestBlockBoundary
