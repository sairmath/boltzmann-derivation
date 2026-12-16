module

public import Boltzmann.Molecule.Cutting.ToyCutRelineFunctor
public import Boltzmann.Molecule.Cutting.ToyCutOperation
public import Boltzmann.Molecule.Cutting.ToyCutOutputFixed

/-!
# Composable local carrier maps for actual cut states

This bundles the previously proved atom/port equivalences, edge embedding,
and primitive commuting laws so that they can be composed along an actual
execution. It is not a molecule isomorphism: there is no line equivalence,
and extra target empty edges are permitted. Output well-formedness remains
the independently proved certificate of `toyCutOutput`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Local incidence correspondence used in the state invariant of actual
cut executions. All maps retain the identities represented by their laws. -/
structure ToyCutIncidenceMap (M N : RawIncidence) where
  atoms : M.Atom ≃ N.Atom
  ports : M.Port ≃ N.Port
  edges : M.Edge ↪ N.Edge
  atomKind : ∀ a, N.atomKind (atoms a) = M.atomKind a
  portAtom : ∀ p, N.portAtom (ports p) = atoms (M.portAtom p)
  portSide : ∀ p, N.portSide (ports p) = M.portSide p
  portEdge : ∀ p, N.portEdge (ports p) = edges (M.portEdge p)
  edgeForm : ∀ e, N.edgeForm (edges e) = M.edgeForm e

namespace ToyCutIncidenceMap

variable {M N P : RawIncidence}

/-- Composition uses the supplied actual maps, never carrier cardinalities. -/
def trans (first : M.ToyCutIncidenceMap N) (second : N.ToyCutIncidenceMap P) :
    M.ToyCutIncidenceMap P where
  atoms := first.atoms.trans second.atoms
  ports := first.ports.trans second.ports
  edges := first.edges.trans second.edges
  atomKind a := (second.atomKind _).trans (first.atomKind a)
  portAtom p := (second.portAtom _).trans (congrArg second.atoms (first.portAtom p))
  portSide p := (second.portSide _).trans (first.portSide p)
  portEdge p := (second.portEdge _).trans (congrArg second.edges (first.portEdge p))
  edgeForm e := (second.edgeForm _).trans (first.edgeForm e)

theorem isCMolecule (map : M.ToyCutIncidenceMap N) (hC : M.IsCMolecule) :
    N.IsCMolecule := by
  intro n
  obtain ⟨m, rfl⟩ := map.atoms.surjective n
  rw [map.atomKind]
  exact hC m

/-- The established refinement functor acts on the actual local maps. -/
noncomputable def refinement (map : M.ToyCutIncidenceMap N) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) :
    (M.toyRefinementPiece S A).ToyCutIncidenceMap
      (N.toyRefinementPiece (S.map map.atoms.toEmbedding) (A.map map.atoms.toEmbedding)) := by
  have hp := toyRelineRefinement_preserves map.atoms map.ports map.edges map.portAtom
    map.portEdge S A hC (map.isCMolecule hC) map.portSide map.edgeForm
  exact
    { atoms := toyRelineRefinementAtomEquiv map.atoms S A
      ports := toyRelineRefinementPortEquiv map.atoms map.ports map.portAtom S A
      edges := toyRelineRefinementEdgeEmbedding map.atoms map.ports map.edges
        map.portAtom map.portEdge S A
      atomKind := hp.1
      portAtom := hp.2.1
      portSide := hp.2.2.1
      portEdge := hp.2.2.2.1
      edgeForm := hp.2.2.2.2 }

end ToyCutIncidenceMap

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

/-- The original fixed-state prototype maps into the actual standalone
fixed output by its explicit atom, port and original-edge-copy maps. -/
noncomputable def toyCutFixedStateMap (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (A : Finset data.incidence.Atom) :
    (data.incidence.toyRefinementPiece Aᶜ Aᶜ).ToyCutIncidenceMap
      (data.toyCutOutput hdata A false).incidence := by
  let layers := data.toyCutLayers hdata A
  let links := data.toyCutLinks hdata A
  let hcut := data.toyCutData_wellFormed hdata A
  have hp := data.incidence.toyCutOutputFixed_preserves A layers links hcut hC
  exact
    { atoms := data.incidence.toyCutOutputFixedAtomEquiv A layers links hcut
      ports := data.incidence.toyCutOutputFixedPortEquiv A layers links hcut
      edges := data.incidence.toyCutOutputFixedEdgeEmbedding A layers links hcut
      atomKind := hp.1
      portAtom := hp.2.1
      portSide := hp.2.2.1
      portEdge := hp.2.2.2.1
      edgeForm := hp.2.2.2.2 }

end Boltzmann.Molecule.MoleculeData
