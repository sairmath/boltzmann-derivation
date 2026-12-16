module

public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# The literal bond graph of an actual complete-component restriction

Paper Definitions 3.1 and 3.13 retain bond identities, including parallel
bonds. For a supplied genuine complete-component restriction, the target's
entire bond graph is isomorphic to the original bond graph induced on the
exact selected atom set. Both endpoints are derived from the SAME actual
edge decoder and the original side incidences, not from a new alignment
assumption or a cardinality comparison.

For a singleton component selection this identifies the target bond circuit
rank with the existing original `moleculeComponentRecollisionNumber`. It
does not yet identify an original line-graph component or collision-event
graph with that target. No C-only hypothesis is needed; an atom-free selected
component yields an empty bond graph without a fabricated atom vertex.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

open Boltzmann.Combinatorics

noncomputable section

variable {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (realization : ComponentRestrictionRealization source target components)

/-- The underlying original bond of a target bond, decoded through the
actual edge equivalence. -/
private def decodedBond (bond : target.incidence.BondEdge) :
    source.incidence.BondEdge :=
  ⟨(realization.edgeEquiv.symm bond.1).1, by
    have form := realization.edgeForm_map
      (realization.edgeEquiv.symm bond.1)
    rw [realization.edgeEquiv.apply_symm_apply] at form
    exact form.symm.trans bond.2⟩

/-- Both decoded endpoints lie in the selected original atom set, by their
actual incidences with the selected decoded edge. -/
private theorem decodedBond_mem
    (bond : target.incidence.BondEdge) :
    realization.decodedBond bond ∈ source.incidence.bondsWithin
      realization.sourceWellFormed.bondOrientation
      (source.atomsInMoleculeComponents components) := by
  let edge := realization.edgeEquiv.symm bond.1
  have incidence := realization.sourceWellFormed.bondOrientation.parentVia_endpoints
    (realization.decodedBond bond)
  rw [source.incidence.mem_bondsWithin]
  exact ⟨(ComponentRestrictionAtom.ofEdgeAt edge _ .bottom incidence.2.1).2,
    (ComponentRestrictionAtom.ofEdgeAt edge _ .top incidence.2.2).2⟩

/-- The actual raw bond identities of the target are exactly the original
bonds whose two endpoint atoms are retained. -/
def bondEquivSelectedSource :
    target.incidence.BondEdge ≃
      source.incidence.BondIn realization.sourceWellFormed.bondOrientation
        (source.atomsInMoleculeComponents components) where
  toFun bond := ⟨realization.decodedBond bond, realization.decodedBond_mem bond⟩
  invFun bond := by
    have endpoints := (source.incidence.mem_bondsWithin
      realization.sourceWellFormed.bondOrientation
      (source.atomsInMoleculeComponents components) bond.1).mp bond.2
    have incidence :=
      realization.sourceWellFormed.bondOrientation.parentVia_endpoints bond.1
    let edge : ComponentRestrictionEdge source components :=
      ⟨bond.1.1, realization.edge_mem_of_atom_mem endpoints.1 incidence.2.1⟩
    exact ⟨realization.edgeEquiv edge,
      (realization.edgeForm_map edge).trans bond.1.2⟩
  left_inv bond := by
    apply Subtype.ext
    exact realization.edgeEquiv.apply_symm_apply bond.1
  right_inv bond := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [decodedBond]
    exact congrArg Subtype.val (realization.edgeEquiv.symm_apply_apply _)

/-- The equivalence retains the literal original raw edge, not merely its
endpoints or its place in a finite enumeration. -/
theorem bondEquivSelectedSource_val (bond : target.incidence.BondEdge) :
    (realization.bondEquivSelectedSource bond).1.1 =
      (realization.edgeEquiv.symm bond.1).1 := rfl

/-- Decode the actual oriented parent incidence, with both endpoint atoms
coming from the SAME restriction. -/
private theorem decoded_parentVia (bond : target.incidence.BondEdge) :
    source.incidence.ParentVia
      (realization.edgeEquiv.symm bond.1).1
      (realization.atomEquiv.symm
        (realization.targetWellFormed.bondOrientation.parentAtom bond)).1
      (realization.atomEquiv.symm
        (realization.targetWellFormed.bondOrientation.childAtom bond)).1 := by
  apply (realization.parentVia_iff
    (realization.edgeEquiv.symm bond.1)
    (realization.atomEquiv.symm
      (realization.targetWellFormed.bondOrientation.parentAtom bond))
    (realization.atomEquiv.symm
      (realization.targetWellFormed.bondOrientation.childAtom bond))).mp
  simpa only [Equiv.apply_symm_apply] using
    realization.targetWellFormed.bondOrientation.parentVia_endpoints bond

/-- The parent selected from the decoded original bond is the original
atom underlying the actual target parent. -/
theorem parentAtom_selectedSource (bond : target.incidence.BondEdge) :
    (realization.atomEquiv.symm
      (realization.targetWellFormed.bondOrientation.parentAtom bond)).1 =
      realization.sourceWellFormed.bondOrientation.parentAtom
        (realization.bondEquivSelectedSource bond).1 := by
  exact realization.sourceWellFormed.bondOrientation.eq_parentAtom_of_parentVia
    (realization.decoded_parentVia bond)

/-- The child selected from the decoded original bond is the original
atom underlying the actual target child. -/
theorem childAtom_selectedSource (bond : target.incidence.BondEdge) :
    (realization.atomEquiv.symm
      (realization.targetWellFormed.bondOrientation.childAtom bond)).1 =
      realization.sourceWellFormed.bondOrientation.childAtom
        (realization.bondEquivSelectedSource bond).1 := by
  exact realization.sourceWellFormed.bondOrientation.eq_childAtom_of_parentVia
    (realization.decoded_parentVia bond)

/-- The whole target atom/bond multigraph is exactly the original graph
induced on the actual retained atom set. -/
def atomBondMultigraphIsoSelectedSource :
    FiniteUndirectedMultigraphIso
      (target.incidence.atomBondMultigraph
        realization.targetWellFormed.bondOrientation)
      (source.incidence.inducedBondMultigraph
        realization.sourceWellFormed.bondOrientation
        (source.atomsInMoleculeComponents components)) where
  vertexEquiv := realization.atomEquiv.symm
  edgeEquiv := realization.bondEquivSelectedSource
  endpoints_map bond := by
    change Sym2.mk
        ⟨realization.sourceWellFormed.bondOrientation.parentAtom
          (realization.bondEquivSelectedSource bond).1, _⟩
        ⟨realization.sourceWellFormed.bondOrientation.childAtom
          (realization.bondEquivSelectedSource bond).1, _⟩ =
      Sym2.map realization.atomEquiv.symm
        (Sym2.mk
          (realization.targetWellFormed.bondOrientation.parentAtom bond)
          (realization.targetWellFormed.bondOrientation.childAtom bond))
    rw [Sym2.map_mk]
    apply congrArg₂ Sym2.mk
    · apply Subtype.ext
      exact (realization.parentAtom_selectedSource bond).symm
    · apply Subtype.ext
      exact (realization.childAtom_selectedSource bond).symm

/-- The graph isomorphism's vertex map is the actual inverse atom decoder. -/
theorem atomBondMultigraphIsoSelectedSource_vertexEquiv :
    realization.atomBondMultigraphIsoSelectedSource.vertexEquiv =
      realization.atomEquiv.symm := rfl

/-- The graph isomorphism's edge map is the literal decoded-bond equivalence. -/
theorem atomBondMultigraphIsoSelectedSource_edgeEquiv :
    realization.atomBondMultigraphIsoSelectedSource.edgeEquiv =
      realization.bondEquivSelectedSource := rfl

/-- The target's global bond rank equals the original Definition 3.13
recollision number on the exact selected atom set. -/
theorem atomBondMultigraph_circuitRank_eq_selectedSourceRecollisionNumber :
    (target.incidence.atomBondMultigraph
      realization.targetWellFormed.bondOrientation).circuitRank =
      source.incidence.recollisionNumber
        realization.sourceWellFormed.bondOrientation
        (source.atomsInMoleculeComponents components) :=
  realization.atomBondMultigraphIsoSelectedSource.circuitRank_eq.trans
    (source.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber
      realization.sourceWellFormed.bondOrientation
      (source.atomsInMoleculeComponents components))

/-- Restriction to one complete component identifies the actual target
bond rank with the existing original component recollision number, also
when the component is an atom-free particle line. -/
theorem atomBondMultigraph_circuitRank_eq_moleculeComponentRecollisionNumber
    {component : source.incidence.MoleculeComponent}
    (single : ComponentRestrictionRealization source target {component}) :
    (target.incidence.atomBondMultigraph
      single.targetWellFormed.bondOrientation).circuitRank =
      source.incidence.moleculeComponentRecollisionNumber
        single.sourceWellFormed.bondOrientation component := by
  classical
  have atoms : source.atomsInMoleculeComponents {component} =
      source.incidence.moleculeComponentAtoms component := by
    ext atom
    simp only [source.mem_atomsInMoleculeComponents_iff,
      MoleculeData.AtomInMoleculeComponents,
      MoleculeData.EdgeInMoleculeComponents, Finset.mem_singleton,
      source.incidence.mem_moleculeComponentAtoms]
  simpa only [RawIncidence.moleculeComponentRecollisionNumber, atoms] using
    single.atomBondMultigraph_circuitRank_eq_selectedSourceRecollisionNumber

end

end Boltzmann.Molecule.ComponentRestrictionRealization
