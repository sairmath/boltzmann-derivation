module

public import Boltzmann.Molecule.LayerCutAtomComponents
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# The whole raw bond rank of an actual temporal layer cut

The original bond multigraph induced on atomsAt(layer) is isomorphic to
the WHOLE atom-bond multigraph of the actual layerCutMoleculeData. Its
vertex map is the existing literal atom naming. Each original internal
bond is mapped through the actual edge naming, and every actual target
bond decodes back through its canonical ParentVia witness. This excludes
synthetic empty edges without discarding original edge identities.

Both endpoint maps commute, so the complete vertex, bond and component
cardinalities agree. The existing induced-multigraph rank identity then
gives the ORIGINAL recollisionNumber on the original layer atom set.
Parallel bonds remain separate; an atom-empty layer has empty vertex and
bond carriers even though its empty particle lines remain in the molecule.
No target rank, connectivity, equivalence, forest or counting premise is
supplied. This is the Section9 layer-rank consumer, not an enumeration.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerRawRecollisionTransport

open Classical Boltzmann.Combinatorics

noncomputable section

private def layerCutAtomBondIso
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    FiniteUndirectedMultigraphIso
      (data.incidence.inducedBondMultigraph wellFormed.bondOrientation
        (data.layers.atomsAt layer))
      ((data.layerCutMoleculeData wellFormed layer).incidence.atomBondMultigraph
        (data.layerCutMoleculeData_wellFormed wellFormed layer).bondOrientation) := by
  let M := data.incidence
  let N := (data.layerCutMoleculeData wellFormed layer).incidence
  let orientation := wellFormed.bondOrientation
  let targetOrientation := (data.layerCutMoleculeData_wellFormed wellFormed layer).bondOrientation
  let selected := data.layers.atomsAt layer
  let parent (bond : M.BondIn orientation selected) : M.AtomIn selected :=
    ⟨orientation.parentAtom bond.1, (M.mem_bondsWithin orientation selected bond.1).mp bond.2 |>.1⟩
  let child (bond : M.BondIn orientation selected) : M.AtomIn selected :=
    ⟨orientation.childAtom bond.1, (M.mem_bondsWithin orientation selected bond.1).mp bond.2 |>.2⟩
  have originalVia (bond : M.BondIn orientation selected) :
      M.ParentVia bond.1.1 (parent bond).1 (child bond).1 :=
    orientation.parentVia_endpoints bond.1
  let retained (bond : M.BondIn orientation selected) : data.LayerIncidentEdge layer :=
    ⟨bond.1.1, by
      obtain ⟨port, atomEq, _sideEq, edgeEq⟩ :=
        (M.edgeAtAtomOnSide_iff _ _ _).mp (originalVia bond).2.1
      exact ⟨port, edgeEq, by rw [atomEq]; exact (parent bond).2⟩⟩
  have namedVia (bond : M.BondIn orientation selected) :
      N.ParentVia (data.layerCutEdgeEquivIdentity layer (Sum.inl (retained bond)))
        (data.layerCutAtomEquivIdentity layer (parent bond))
        (data.layerCutAtomEquivIdentity layer (child bond)) :=
    (data.layerCutRawIncidence_parentVia_naming_iff wellFormed layer
      (data.layerCutInitialLinkCount layer) (retained bond) (parent bond) (child bond)).mpr
        (originalVia bond)
  let edgeMap (bond : M.BondIn orientation selected) : N.BondEdge :=
    ⟨data.layerCutEdgeEquivIdentity layer (Sum.inl (retained bond)), (namedVia bond).1⟩
  have injective : Function.Injective edgeMap := by
    intro first second equal
    have named := congrArg Subtype.val equal
    have same : retained first = retained second :=
      Sum.inl.inj ((data.layerCutEdgeEquivIdentity layer).injective named)
    exact Subtype.ext (Subtype.ext
      (congrArg (fun edge : data.LayerIncidentEdge layer => edge.1) same))
  have surjective : Function.Surjective edgeMap := by
    intro bond
    obtain ⟨edge, decoded, via⟩ := data.layerCutRawIncidence_parentVia_decode
      wellFormed layer (data.layerCutInitialLinkCount layer) bond.1
      (targetOrientation.parentAtom bond) (targetOrientation.childAtom bond)
      (targetOrientation.parentVia_endpoints bond)
    let originalBond : M.BondEdge := ⟨edge.1, via.1⟩
    have parentEq :
        ((data.layerCutAtomEquivIdentity layer).symm
          (targetOrientation.parentAtom bond)).1 = orientation.parentAtom originalBond :=
      orientation.eq_parentAtom_of_parentVia via
    have childEq :
        ((data.layerCutAtomEquivIdentity layer).symm
          (targetOrientation.childAtom bond)).1 = orientation.childAtom originalBond :=
      orientation.eq_childAtom_of_parentVia via
    have member : originalBond ∈ M.bondsWithin orientation selected := by
      apply (M.mem_bondsWithin orientation selected originalBond).mpr
      constructor
      · rw [← parentEq]
        exact ((data.layerCutAtomEquivIdentity layer).symm
          (targetOrientation.parentAtom bond)).2
      · rw [← childEq]
        exact ((data.layerCutAtomEquivIdentity layer).symm
          (targetOrientation.childAtom bond)).2
    let original : M.BondIn orientation selected := ⟨originalBond, member⟩
    refine ⟨original, ?_⟩
    apply Subtype.ext
    have retainedEq : retained original = edge := Subtype.ext rfl
    change data.layerCutEdgeEquivIdentity layer (Sum.inl (retained original)) = bond.1
    rw [retainedEq]
    have named := congrArg (data.layerCutEdgeEquivIdentity layer) decoded
    rw [Equiv.apply_symm_apply] at named
    exact named.symm
  let edges : M.BondIn orientation selected ≃ N.BondEdge :=
    Equiv.ofBijective edgeMap ⟨injective, surjective⟩
  refine {
    vertexEquiv := data.layerCutAtomEquivIdentity layer
    edgeEquiv := edges
    endpoints_map := ?_ }
  intro bond
  change Sym2.mk (targetOrientation.parentAtom (edgeMap bond))
      (targetOrientation.childAtom (edgeMap bond)) =
    Sym2.map (data.layerCutAtomEquivIdentity layer) (Sym2.mk (parent bond) (child bond))
  rw [Sym2.map_mk]
  exact congrArg₂ Sym2.mk
    (targetOrientation.eq_parentAtom_of_parentVia (namedVia bond)).symm
    (targetOrientation.eq_childAtom_of_parentVia (namedVia bond)).symm

/-- The actual layer cut's WHOLE raw atom-bond rank is exactly the
original recollision number induced on the SAME physical layer atoms. -/
theorem layerCut_atomBond_circuitRank_eq_original_recollisionNumber
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) :
    ((data.layerCutMoleculeData wellFormed layer).incidence.atomBondMultigraph
      (data.layerCutMoleculeData_wellFormed wellFormed layer).bondOrientation).circuitRank =
      data.incidence.recollisionNumber wellFormed.bondOrientation
        (data.layers.atomsAt layer) := by
  exact (layerCutAtomBondIso data wellFormed layer).circuitRank_eq.symm.trans
    (data.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber
      wellFormed.bondOrientation (data.layers.atomsAt layer))

end

end Boltzmann.Molecule.ActualLayerRawRecollisionTransport
