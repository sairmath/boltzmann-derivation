module

public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# Literal bond graphs under complete-component restriction

A restriction to complete molecule components keeps an edge exactly when
it keeps either incident atom. Consequently its actual bond identities are
precisely the bonds induced on its retained atom set. The existing carrier
equivalences and side-incidence laws identify their oriented endpoints.

This constructs a genuine multigraph isomorphism before deriving the
recollision-rank identity. Empty atom sets and atom-free particle lines are
allowed. No cardinality equality is used to manufacture a bond map, and no
connectivity assumption on an arbitrary atom subset is substituted for
whole-component restriction. Canonical restriction existence is already
proved in the imported source API.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.ComponentRestrictionRealization

open Boltzmann.Combinatorics

variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}

private theorem selected_edge_of_incident_atom
    {atom : source.incidence.Atom} {edge : source.incidence.Edge} {side : Side}
    (selected : atom ∈ source.atomsInMoleculeComponents components)
    (incident : source.incidence.EdgeAtAtomOnSide atom side edge) :
    edge ∈ source.edgesInMoleculeComponents components := by
  obtain ⟨anchor, anchorSide, anchorSelected, anchorIncident⟩ :=
    (source.mem_atomsInMoleculeComponents_iff components atom).mp selected
  have equal := (source.incidence.moleculeComponentOfEdge_eq_iff anchor edge).mpr
    (Relation.EqvGen.rel _ _ ⟨atom, anchorSide, side, anchorIncident, incident⟩)
  apply (source.mem_edgesInMoleculeComponents_iff components edge).mpr
  change source.incidence.moleculeComponentOfEdge edge ∈ components
  rw [← equal]
  exact anchorSelected

private theorem bond_side_incident (orientation : source.incidence.BondOrientationWellFormed)
    (bond : source.incidence.BondEdge) (side : Side) :
    source.incidence.EdgeAtAtomOnSide
      (source.incidence.portAtom (orientation.portOnSide bond side)) side bond.1 := by
  rw [source.incidence.edgeAtAtomOnSide_iff]
  exact ⟨orientation.portOnSide bond side, rfl, by simp, by simp⟩

/-- A raw bond has both endpoints in the retained atom set exactly when its
literal edge belongs to one of the selected complete components. -/
theorem alexander_bond_selected_iff
    (realization : ComponentRestrictionRealization source target components)
    (bond : source.incidence.BondEdge) :
    bond ∈ source.incidence.bondsWithin realization.sourceWellFormed.bondOrientation
        (source.atomsInMoleculeComponents components) ↔
      bond.1 ∈ source.edgesInMoleculeComponents components := by
  rw [source.incidence.mem_bondsWithin]
  constructor
  · intro endpoints
    exact selected_edge_of_incident_atom endpoints.1
      (bond_side_incident realization.sourceWellFormed.bondOrientation bond .bottom)
  · intro edgeSelected
    have endpointSelected : ∀ side,
        source.incidence.portAtom
            (realization.sourceWellFormed.bondOrientation.portOnSide bond side) ∈
          source.atomsInMoleculeComponents components := by
      intro side
      apply (source.mem_atomsInMoleculeComponents_iff components _).mpr
      exact ⟨bond.1, side,
        (source.mem_edgesInMoleculeComponents_iff components bond.1).mp edgeSelected,
        bond_side_incident realization.sourceWellFormed.bondOrientation bond side⟩
    exact ⟨endpointSelected .bottom, endpointSelected .top⟩

/-- The literal retained bond carrier is equivalent to the target's actual
raw bonds, including distinct parallel bond identities. -/
def alexander_retainedBondEquiv
    (realization : ComponentRestrictionRealization source target components) :
    source.incidence.BondIn realization.sourceWellFormed.bondOrientation
        (source.atomsInMoleculeComponents components) ≃ target.incidence.BondEdge where
  toFun bond := ⟨realization.edgeEquiv
    ⟨bond.1.1, (realization.alexander_bond_selected_iff bond.1).mp bond.2⟩, by
      rw [realization.edgeForm_map]
      exact bond.1.2⟩
  invFun bond := by
    let edge := realization.edgeEquiv.symm bond.1
    have form : source.incidence.edgeForm edge.1 = .bond := by
      rw [← realization.edgeForm_map edge, realization.edgeEquiv.apply_symm_apply]
      exact bond.2
    exact ⟨⟨edge.1, form⟩,
      (realization.alexander_bond_selected_iff ⟨edge.1, form⟩).mpr edge.2⟩
  left_inv bond := by
    apply Subtype.ext
    apply Subtype.ext
    change (realization.edgeEquiv.symm (realization.edgeEquiv
      ⟨bond.1.1, (realization.alexander_bond_selected_iff bond.1).mp bond.2⟩)).1 = bond.1.1
    exact congrArg (fun edge : ComponentRestrictionEdge source components => edge.1)
      (realization.edgeEquiv.symm_apply_apply _)
  right_inv bond := by
    apply Subtype.ext
    exact realization.edgeEquiv.apply_symm_apply bond.1

/-- The retained source atom at either oriented endpoint of a retained bond. -/
def alexander_retainedBondEndpoint
    (realization : ComponentRestrictionRealization source target components)
    (bond : source.incidence.BondIn realization.sourceWellFormed.bondOrientation
      (source.atomsInMoleculeComponents components)) (side : Side) :
    ComponentRestrictionAtom source components :=
  ⟨source.incidence.portAtom
    (realization.sourceWellFormed.bondOrientation.portOnSide bond.1 side), by
      have endpoints := (source.incidence.mem_bondsWithin
        realization.sourceWellFormed.bondOrientation _ bond.1).mp bond.2
      cases side with
      | bottom => exact endpoints.1
      | top => exact endpoints.2⟩

/-- Both oriented bond endpoints commute with the actual restriction maps. -/
theorem alexander_retainedBondEndpoint_map
    (realization : ComponentRestrictionRealization source target components)
    (bond : source.incidence.BondIn realization.sourceWellFormed.bondOrientation
      (source.atomsInMoleculeComponents components)) (side : Side) :
    target.incidence.portAtom
        (realization.targetWellFormed.bondOrientation.portOnSide
          (realization.alexander_retainedBondEquiv bond) side) =
      realization.atomEquiv (realization.alexander_retainedBondEndpoint bond side) := by
  apply realization.targetWellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
    (bond_side_incident realization.targetWellFormed.bondOrientation
      (realization.alexander_retainedBondEquiv bond) side)
  exact (realization.edgeAtAtomOnSide_iff
    (realization.alexander_retainedBondEndpoint bond side) side
    ⟨bond.1.1, (realization.alexander_bond_selected_iff bond.1).mp bond.2⟩).mpr
      (bond_side_incident realization.sourceWellFormed.bondOrientation bond.1 side)

/-- The induced source bond graph and the complete target raw bond graph
are isomorphic on actual atom and bond carriers, preserving side orientation. -/
def alexander_inducedBondGraphIso
    (realization : ComponentRestrictionRealization source target components) :
    FiniteUndirectedMultigraphIso
      (source.incidence.inducedBondMultigraph realization.sourceWellFormed.bondOrientation
        (source.atomsInMoleculeComponents components))
      (target.incidence.atomBondMultigraph realization.targetWellFormed.bondOrientation) where
  vertexEquiv := realization.atomEquiv
  edgeEquiv := realization.alexander_retainedBondEquiv
  endpoints_map bond := by
    change Sym2.mk _ _ = Sym2.map realization.atomEquiv (Sym2.mk _ _)
    rw [Sym2.map_mk]
    exact congrArg₂ Sym2.mk
      (realization.alexander_retainedBondEndpoint_map bond .bottom)
      (realization.alexander_retainedBondEndpoint_map bond .top)

/-- The source recollision number of complete retained components is exactly
the target's raw bond circuit rank, including the empty-atom case. -/
theorem alexander_recollisionNumber_eq_targetBondRank
    (realization : ComponentRestrictionRealization source target components) :
    source.incidence.recollisionNumber realization.sourceWellFormed.bondOrientation
        (source.atomsInMoleculeComponents components) =
      (target.incidence.atomBondMultigraph realization.targetWellFormed.bondOrientation).circuitRank := by
  rw [← source.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber]
  exact realization.alexander_inducedBondGraphIso.circuitRank_eq

end Boltzmann.Molecule.ComponentRestrictionRealization
