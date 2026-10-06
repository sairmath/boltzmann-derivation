module

public import Boltzmann.Molecule.AllLineAtomPrefixOriginalBoundsMolecule
public import Boltzmann.Molecule.RecollisionMultigraph
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# The actual all-line prefix retains precisely the induced original bonds

Definitions 3.13, 3.19 and Proposition 12.9(8), proof Part 3. The eventual
single-root count must interpret cycles in the PARTICULAR closed-prefix
component. This file constructs its missing literal bond representation:
the original induced bond graph is isomorphic to the actual all-line prefix
bond graph, using the original retained atom and bond identities. Parallel
bonds are preserved. Synthetic empty edges cannot be bonds. No component
rank inference from a global sum is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical Boltzmann.Combinatorics

noncomputable section

private theorem c2632_internal_of_endpoints (data : MoleculeData)
    (wf : data.WellFormed) (selected : AtomSubmolecule data)
    (bond : data.incidence.BondIn wf.bondOrientation selected) :
    BondInternalToAtomSubmolecule data selected bond.1.1 := by
  have members := (data.incidence.mem_bondsWithin wf.bondOrientation selected bond.1).mp
    bond.2
  have via := wf.bondOrientation.parentVia_endpoints bond.1
  refine ⟨bond.1.2, ?_⟩
  intro port member
  have atEdge := (data.incidence.mem_portsOfEdge bond.1.1 port).mp member
  cases sideEq : data.incidence.portSide port with
  | bottom =>
      have parentEq := wf.bondOrientation.eq_parentAtom_of_parentVia
        (show data.incidence.ParentVia bond.1.1 (data.incidence.portAtom port)
          (wf.bondOrientation.childAtom bond.1) from
          ⟨bond.1.2, (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
            ⟨port, rfl, sideEq, atEdge⟩, via.2.2⟩)
      rw [parentEq]
      exact members.1
  | top =>
      have childEq := wf.bondOrientation.eq_childAtom_of_parentVia
        (show data.incidence.ParentVia bond.1.1 (wf.bondOrientation.parentAtom bond.1)
          (data.incidence.portAtom port) from
          ⟨bond.1.2, via.2.1, (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
            ⟨port, rfl, sideEq, atEdge⟩⟩)
      rw [childEq]
      exact members.2

/-- The ORIGINAL induced bond graph and the actual completed all-line
prefix bond graph have exactly the same atoms, bonds and unordered
endpoints under their literal finite naming. No graph-alignment premise
is supplied, and no synthetic empty edge or crossing free end is a bond. -/
def allLineAtomPrefixAtomBondGraphIso (data : MoleculeData)
    (wf : data.WellFormed) (selected : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected) :
    FiniteUndirectedMultigraphIso
      (data.incidence.inducedBondMultigraph wf.bondOrientation selected)
      ((data.allLineAtomPrefixOriginalBoundsMolecule wf selected closed).incidence.atomBondMultigraph
        (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed wf selected closed).bondOrientation) := by
  let M := data.incidence
  let N := data.allLineAtomPrefixRawIncidence selected
  let orientation := wf.bondOrientation
  let targetOrientation :=
    (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed wf selected closed).bondOrientation
  let parent (bond : M.BondIn orientation selected) : M.AtomIn selected :=
    ⟨orientation.parentAtom bond.1, (M.mem_bondsWithin orientation selected bond.1).mp bond.2 |>.1⟩
  let child (bond : M.BondIn orientation selected) : M.AtomIn selected :=
    ⟨orientation.childAtom bond.1, (M.mem_bondsWithin orientation selected bond.1).mp bond.2 |>.2⟩
  have originalVia (bond : M.BondIn orientation selected) :
      M.ParentVia bond.1.1 (parent bond).1 (child bond).1 :=
    orientation.parentVia_endpoints bond.1
  let retained (bond : M.BondIn orientation selected) : RetainedSubmoleculeEdge data selected :=
    ⟨bond.1.1, by
      obtain ⟨port, atomEq, _sideEq, edgeEq⟩ :=
        (M.edgeAtAtomOnSide_iff _ _ _).mp (originalVia bond).2.1
      exact ⟨port, edgeEq, by rw [atomEq]; exact (parent bond).2⟩⟩
  have namedVia (bond : M.BondIn orientation selected) :
      N.ParentVia (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl (retained bond)))
        (data.allLineAtomPrefixAtomEquivIdentity selected (parent bond))
        (data.allLineAtomPrefixAtomEquivIdentity selected (child bond)) := by
    refine ⟨?_, ?_, ?_⟩
    · change (data.allLineAtomPrefixRawIncidence selected).edgeForm
        (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl (retained bond))) = .bond
      rw [data.allLineAtomPrefixRawIncidence_edgeForm_naming]
      exact (data.allLineAtomPrefixEdgeForm_retained selected (retained bond)).unique
        (.internalBond (data.c2632_internal_of_endpoints wf selected bond))
    · exact (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff selected
        (parent bond) .bottom (retained bond)).mpr (originalVia bond).2.1
    · exact (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff selected
        (child bond) .top (retained bond)).mpr (originalVia bond).2.2
  let edgeMap (bond : M.BondIn orientation selected) : N.BondEdge :=
    ⟨data.allLineAtomPrefixEdgeEquivIdentity selected (.inl (retained bond)), (namedVia bond).1⟩
  have injective : Function.Injective edgeMap := by
    intro first second equal
    have named := congrArg Subtype.val equal
    have same : retained first = retained second :=
      Sum.inl.inj ((data.allLineAtomPrefixEdgeEquivIdentity selected).injective named)
    exact Subtype.ext (Subtype.ext
      (congrArg (fun edge : RetainedSubmoleculeEdge data selected => edge.1) same))
  have surjective : Function.Surjective edgeMap := by
    intro bond
    obtain ⟨edge, decoded, internal⟩ :=
      data.allLineAtomPrefixRawIncidence_bond_decode selected bond.1 bond.2
    have edgeName : data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge) = bond.1 := by
      have named := congrArg (data.allLineAtomPrefixEdgeEquivIdentity selected) decoded
      rw [Equiv.apply_symm_apply] at named
      exact named.symm
    let sourceParent := (data.allLineAtomPrefixAtomEquivIdentity selected).symm
      (targetOrientation.parentAtom bond)
    let sourceChild := (data.allLineAtomPrefixAtomEquivIdentity selected).symm
      (targetOrientation.childAtom bond)
    have targetVia := targetOrientation.parentVia_endpoints bond
    have via : M.ParentVia edge.1 sourceParent.1 sourceChild.1 := by
      refine ⟨internal.1, ?_, ?_⟩
      · apply (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff selected
          sourceParent .bottom edge).mp
        simpa only [allLineAtomPrefixOriginalBoundsMolecule,
          sourceParent, Equiv.apply_symm_apply, edgeName] using targetVia.2.1
      · apply (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff selected
          sourceChild .top edge).mp
        simpa only [allLineAtomPrefixOriginalBoundsMolecule,
          sourceChild, Equiv.apply_symm_apply, edgeName] using targetVia.2.2
    let originalBond : M.BondEdge := ⟨edge.1, via.1⟩
    have parentEq : sourceParent.1 = orientation.parentAtom originalBond :=
      orientation.eq_parentAtom_of_parentVia via
    have childEq : sourceChild.1 = orientation.childAtom originalBond :=
      orientation.eq_childAtom_of_parentVia via
    have member : originalBond ∈ M.bondsWithin orientation selected := by
      apply (M.mem_bondsWithin orientation selected originalBond).mpr
      constructor
      · rw [← parentEq]
        exact sourceParent.2
      · rw [← childEq]
        exact sourceChild.2
    let original : M.BondIn orientation selected := ⟨originalBond, member⟩
    refine ⟨original, ?_⟩
    apply Subtype.ext
    have retainedEq : retained original = edge := Subtype.ext rfl
    change data.allLineAtomPrefixEdgeEquivIdentity selected (.inl (retained original)) = bond.1
    rw [retainedEq]
    exact edgeName
  let edges : M.BondIn orientation selected ≃ N.BondEdge :=
    Equiv.ofBijective edgeMap ⟨injective, surjective⟩
  refine {
    vertexEquiv := data.allLineAtomPrefixAtomEquivIdentity selected
    edgeEquiv := edges
    endpoints_map := ?_ }
  intro bond
  change Sym2.mk (targetOrientation.parentAtom (edgeMap bond))
      (targetOrientation.childAtom (edgeMap bond)) =
    Sym2.map (data.allLineAtomPrefixAtomEquivIdentity selected) (Sym2.mk (parent bond) (child bond))
  rw [Sym2.map_mk]
  exact congrArg₂ Sym2.mk
    (targetOrientation.eq_parentAtom_of_parentVia (namedVia bond)).symm
    (targetOrientation.eq_childAtom_of_parentVia (namedVia bond)).symm

end
end Boltzmann.Molecule.MoleculeData
