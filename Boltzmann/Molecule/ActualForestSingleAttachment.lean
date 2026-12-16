module

public import Boltzmann.Molecule.Cutting.TreeCount
public import Boltzmann.Molecule.Cutting.ToyComponentCount

/-!
# One literal attachment to each surviving forest component

Locked arXiv:2408.07818v3, printed92--93, Proposition9.8 proof part2,
Figure17. Removing a nonempty connected block from a connected forest
leaves components with exactly one attachment bond to that block.

The existing `toy_forest_boundary_endpoints_unique` already proves both
endpoint equalities, and `toyBoundaryComponent_surjective` already proves
that every residual component has an attachment. Neither argument is
repeated here. The additional step uses the no-parallel-bond clause of
the literal `NoBondCycle` predicate to identify the ORIGINAL bond IDs.
The final unique witness contains the edge and both original endpoint
atoms, with the outside endpoint in the specified component quotient.

No C-kind, fixed-end, global parent-uniqueness, or assumed attachment
uniqueness is required. No bond is retagged in this theorem. In particular,
the later paper operation that makes a crossing edge free is not confused
with the separate cutting API that creates fixed ports. Original unary
branches and isolated empty edges are unchanged; empty edges cannot be
attachment bonds. This does not construct the alternating block cover.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestSingleAttachment

/-- Two bonds from a connected peeled block to the same residual
component have identical inside endpoints, outside endpoints, and
literal original edge identities. -/
theorem attachment_bonds_eq
    (M : RawIncidence) (forest : M.NoBondCycle)
    {carrier peeled : Finset M.Atom} (subset : peeled ⊆ carrier)
    (connectedPeeled : (M.bondSimpleGraph peeled).Preconnected)
    (firstInside secondInside : M.AtomIn peeled)
    (firstOutside secondOutside : M.AtomIn (carrier \ peeled))
    (firstEdge secondEdge : M.Edge)
    (firstBond : M.BondBetween firstEdge firstInside.1 firstOutside.1)
    (secondBond : M.BondBetween secondEdge secondInside.1 secondOutside.1)
    (sameComponent : M.SameBondComponentWithin (carrier \ peeled)
      firstOutside secondOutside) :
    firstInside = secondInside ∧ firstOutside = secondOutside ∧ firstEdge = secondEdge := by
  let inclusion : M.bondSimpleGraph carrier →g M.bondGraph :=
    { toFun := Subtype.val
      map_rel' := by
        intro first second adjacent
        obtain ⟨different, parent | child⟩ :=
          (M.bondSimpleGraph_adj carrier first second).mp adjacent
        · obtain ⟨edge, via⟩ := parent
          exact (M.bondGraph_adj_iff first.1 second.1).mpr
            ⟨fun equal => different (Subtype.ext equal), edge, Or.inl via⟩
        · obtain ⟨edge, via⟩ := child
          exact (M.bondGraph_adj_iff first.1 second.1).mpr
            ⟨fun equal => different (Subtype.ext equal), edge, Or.inr via⟩ }
  have injective : Function.Injective inclusion := by
    intro first second equal
    exact Subtype.ext equal
  have inducedForest : (M.bondSimpleGraph carrier).IsAcyclic :=
    SimpleGraph.IsAcyclic.comap inclusion injective forest.1
  obtain ⟨insideEqual, outsideEqual⟩ :=
    M.toy_forest_boundary_endpoints_unique subset inducedForest connectedPeeled
      firstInside secondInside firstOutside secondOutside
      (M.bondAdjacent_of_bondBetween firstBond)
      (M.bondAdjacent_of_bondBetween secondBond) sameComponent
  have secondSame : M.BondBetween secondEdge firstInside.1 firstOutside.1 := by
    rw [insideEqual, outsideEqual]
    exact secondBond
  exact ⟨insideEqual, outsideEqual,
    forest.2.2 firstEdge secondEdge firstInside.1 firstOutside.1 firstBond secondSame⟩

/-- Every actual residual component has one unique attachment triple:
its original bond, its atom in the peeled block, and its surviving atom.
Thus the component's external attachment atom is derived, not supplied. -/
theorem existsUnique_attachment_to_residual_component
    (M : RawIncidence) (forest : M.NoBondCycle)
    {carrier peeled : Finset M.Atom} (subset : peeled ⊆ carrier)
    (nonemptyPeeled : peeled.Nonempty)
    (connectedCarrier : (M.bondSimpleGraph carrier).Preconnected)
    (connectedPeeled : (M.bondSimpleGraph peeled).Preconnected)
    (component : M.BondComponent (carrier \ peeled)) :
    ∃! attachment : M.Edge × M.AtomIn peeled × M.AtomIn (carrier \ peeled),
      M.BondBetween attachment.1 attachment.2.1.1 attachment.2.2.1 ∧
        M.atomBondComponent (carrier \ peeled) attachment.2.2 = component := by
  classical
  obtain ⟨boundary, componentEqual⟩ :=
    M.toyBoundaryComponent_surjective subset nonemptyPeeled connectedCarrier component
  obtain ⟨outsideMember, inside, insideMember, adjacent⟩ :=
    Finset.mem_filter.mp boundary.2
  let outside : M.AtomIn (carrier \ peeled) := ⟨boundary.1, outsideMember⟩
  let insideAtom : M.AtomIn peeled := ⟨inside, insideMember⟩
  have belongs : M.atomBondComponent (carrier \ peeled) outside = component := componentEqual
  have actualBond : ∃ edge : M.Edge, M.BondBetween edge insideAtom.1 outside.1 := by
    rcases adjacent with ⟨edge, via⟩ | ⟨edge, via⟩
    · exact ⟨edge, Or.inl via⟩
    · exact ⟨edge, Or.inr via⟩
  obtain ⟨edge, bond⟩ := actualBond
  refine ⟨(edge, insideAtom, outside), ⟨bond, belongs⟩, ?_⟩
  rintro ⟨otherEdge, otherInside, otherOutside⟩ ⟨otherBond, otherBelongs⟩
  have sameComponent : M.SameBondComponentWithin (carrier \ peeled) otherOutside outside :=
    (M.bondComponentMk_eq_iff (carrier \ peeled) otherOutside outside).mp
      (otherBelongs.trans belongs.symm)
  obtain ⟨insideEqual, outsideEqual, edgeEqual⟩ :=
    attachment_bonds_eq M forest subset connectedPeeled otherInside insideAtom
      otherOutside outside otherEdge edge otherBond bond sameComponent
  exact Prod.ext edgeEqual (Prod.ext insideEqual outsideEqual)

end Boltzmann.Molecule.ActualForestSingleAttachment
