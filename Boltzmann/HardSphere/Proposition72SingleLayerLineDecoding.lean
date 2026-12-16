module

public import Boltzmann.HardSphere.Proposition72SingleLayerEdgeDecoding
public import Boltzmann.Molecule.LineEquivOfLocalPortIncidence

/-!
# Actual single-layer code equality recovers every original particle line

The local primitive incidence datum is constructed from the actual code:
the port kernel, full empty-edge transport and local serial pairing have
already been proved. The original line-path certificates then produce the
complete original line equivalence and its exact owner law. In particular,
empty particle lines remain present without artificial incident ports.
Initial links, root labels and layer lifespan data are separate fields.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

variable (M N : LabeledMolecule)
variable (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
variable (allM : ∀ atom, atom ∈ M.data.layers.atomsAt layerM)
variable (allN : ∀ atom, atom ∈ N.data.layers.atomsAt layerN)
variable (same : proposition72ActualSingleLayerIncidenceCode M layerM =
  proposition72ActualSingleLayerIncidenceCode N layerN)

private abbrev forestSame := proposition72SingleLayerIncidenceCode_forest M N layerM layerN same

/-- Construct all required local laws from the actual code; no line map,
global line kernel or primitive incidence law is a supplied hypothesis. -/
def proposition72SingleLayerLocalPortIncidenceEquiv :
    LocalPortIncidenceEquiv M.data.incidence N.data.incidence where
  atomEquiv := proposition72SingleLayerAtomEquiv M N layerM layerN allM allN
    (forestSame M N layerM layerN same)
  edgeEquiv := proposition72SingleLayerEdgeEquiv M N layerM layerN allM allN same
  portEquiv := proposition72SingleLayerPortEquiv M N layerM layerN allM allN
    (forestSame M N layerM layerN same)
  portAtom_map := proposition72SingleLayerPortEquiv_atom M N layerM layerN allM allN
    (forestSame M N layerM layerN same)
  portEdge_map port := (proposition72SingleLayerEdgeEquiv_portEdge M N layerM layerN allM allN same port).symm
  portSide_map := proposition72SingleLayerPortEquiv_side M N layerM layerN allM allN
    (forestSame M N layerM layerN same)
  sameLineAtAtom := proposition72SingleLayerPortEquiv_sameLineAtAtom M N layerM layerN allM allN
    (forestSame M N layerM layerN same)

/-- Every original single-layer particle line is recovered from the actual
code, including all empty lines through the complete original edge carrier. -/
def proposition72SingleLayerLineEquiv : M.data.incidence.Line ≃ N.data.incidence.Line :=
  (proposition72SingleLayerLocalPortIncidenceEquiv M N layerM layerN allM allN same).lineEquiv
    M.wellFormed.linePathWellFormed N.wellFormed.linePathWellFormed

/-- The recovered original owner agrees on every original edge, including
empty edges and both fixed and free ends. -/
theorem proposition72SingleLayerLineEquiv_owner (edge : M.data.incidence.Edge) :
    proposition72SingleLayerLineEquiv M N layerM layerN allM allN same
        (M.data.incidence.lineOfEdge edge) =
      N.data.incidence.lineOfEdge
        (proposition72SingleLayerEdgeEquiv M N layerM layerN allM allN same edge) :=
  (proposition72SingleLayerLocalPortIncidenceEquiv M N layerM layerN allM allN same).lineEquiv_lineOfEdge
    M.wellFormed.linePathWellFormed N.wellFormed.linePathWellFormed edge

/-- Every original atomic port also reads precisely its recovered original
particle line, using the same port decoder as the forest and extra word. -/
theorem proposition72SingleLayerLineEquiv_portOwner (port : M.data.incidence.Port) :
    proposition72SingleLayerLineEquiv M N layerM layerN allM allN same
        (M.data.incidence.lineOfEdge (M.data.incidence.portEdge port)) =
      N.data.incidence.lineOfEdge (N.data.incidence.portEdge
        (proposition72SingleLayerPortEquiv M N layerM layerN allM allN
          (forestSame M N layerM layerN same) port)) := by
  rw [proposition72SingleLayerLineEquiv_owner, proposition72SingleLayerEdgeEquiv_portEdge]

end
end Boltzmann.HardSphere
