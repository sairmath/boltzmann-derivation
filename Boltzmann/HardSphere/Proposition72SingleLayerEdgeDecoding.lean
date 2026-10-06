module

public import Boltzmann.HardSphere.Proposition72SingleLayerPortKernel
public import Boltzmann.Molecule.EdgeEquivOfPortKernel

/-!
# All original single-layer edges, including every empty edge

The code records the existing actual decorated forest and extra-bond word
together with the number of original empty edges. Equality of this code
supplies the complete empty-edge enumeration transport. The actual proved
port kernel recovers all remaining edges through the existing construction.
The resulting edge equivalence preserves original fixed/free/bond/empty
forms; empty edges are never inferred from port data or discarded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- Every original empty edge, with its literal original identity. -/
abbrev Proposition72EmptyEdge (M : LabeledMolecule) :=
  {edge : M.data.incidence.Edge // M.data.incidence.edgeForm edge = .emptyEnd}

/-- Add the complete empty-edge count to the already counted actual code.
No arbitrary original edge names or particle-line labels enter this code. -/
def proposition72ActualSingleLayerIncidenceCode (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    SlotForestShape.SizedWithExtraBonds Proposition72AtomDecoration 4 × ℕ :=
  (proposition72ActualSizedExtraBondCode M layer, Fintype.card (Proposition72EmptyEdge M))

variable (M N : LabeledMolecule)
variable (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
variable (allM : ∀ atom, atom ∈ M.data.layers.atomsAt layerM)
variable (allN : ∀ atom, atom ∈ N.data.layers.atomsAt layerN)
variable (same : proposition72ActualSingleLayerIncidenceCode M layerM =
  proposition72ActualSingleLayerIncidenceCode N layerN)

include same in
/-- Full code equality retains the actual decorated/extra-bond code. -/
theorem proposition72SingleLayerIncidenceCode_forest :
    proposition72ActualSizedExtraBondCode M layerM =
      proposition72ActualSizedExtraBondCode N layerN := congrArg Prod.fst same

private abbrev forestSame := proposition72SingleLayerIncidenceCode_forest M N layerM layerN same

/-- The complete empty-edge map uses the actual enumeration of every empty
edge on both sides, including the empty carrier when the count is zero. -/
def proposition72SingleLayerEmptyEdgeEquiv : Proposition72EmptyEdge M ≃ Proposition72EmptyEdge N :=
  (Fintype.equivFin (Proposition72EmptyEdge M)).trans
    ((finCongr (congrArg Prod.snd same)).trans (Fintype.equivFin (Proposition72EmptyEdge N)).symm)

/-- Recover every original edge from the actual proved port kernel and
the full code's separately decoded empty-edge carrier. -/
def proposition72SingleLayerEdgeEquiv : M.data.incidence.Edge ≃ N.data.incidence.Edge :=
  M.data.incidence.edgeEquivOfPortKernelAndEmptyEdges N.data.incidence
    M.wellFormed.linePathWellFormed N.wellFormed.linePathWellFormed
    (proposition72SingleLayerPortEquiv M N layerM layerN allM allN
      (forestSame M N layerM layerN same))
    (proposition72SingleLayerPortEquiv_kernel M N layerM layerN allM allN
      (forestSame M N layerM layerN same))
    (proposition72SingleLayerEmptyEdgeEquiv M N layerM layerN same)

/-- Every original port reads exactly the recovered original edge. -/
theorem proposition72SingleLayerEdgeEquiv_portEdge (port : M.data.incidence.Port) :
    proposition72SingleLayerEdgeEquiv M N layerM layerN allM allN same
        (M.data.incidence.portEdge port) =
      N.data.incidence.portEdge (proposition72SingleLayerPortEquiv M N layerM layerN allM allN
        (forestSame M N layerM layerN same) port) :=
  M.data.incidence.edgeEquivOfPortKernelAndEmptyEdges_portEdge N.data.incidence
    M.wellFormed.linePathWellFormed N.wellFormed.linePathWellFormed
    (proposition72SingleLayerPortEquiv M N layerM layerN allM allN
      (forestSame M N layerM layerN same))
    (proposition72SingleLayerPortEquiv_kernel M N layerM layerN allM allN
      (forestSame M N layerM layerN same))
    (proposition72SingleLayerEmptyEdgeEquiv M N layerM layerN same) port

/-- On original empty edges the full map is precisely the counted
empty-edge transport, not a port-generated surrogate. -/
theorem proposition72SingleLayerEdgeEquiv_empty (edge : Proposition72EmptyEdge M) :
    proposition72SingleLayerEdgeEquiv M N layerM layerN allM allN same edge.1 =
      (proposition72SingleLayerEmptyEdgeEquiv M N layerM layerN same edge).1 :=
  M.data.incidence.edgeEquivOfPortKernelAndEmptyEdges_empty N.data.incidence
    M.wellFormed.linePathWellFormed N.wellFormed.linePathWellFormed
    (proposition72SingleLayerPortEquiv M N layerM layerN allM allN
      (forestSame M N layerM layerN same))
    (proposition72SingleLayerPortEquiv_kernel M N layerM layerN allM allN
      (forestSame M N layerM layerN same))
    (proposition72SingleLayerEmptyEdgeEquiv M N layerM layerN same) edge

/-- The full map preserves all original edge forms, including fixed/free
status and every empty edge. -/
theorem proposition72SingleLayerEdgeEquiv_edgeForm (edge : M.data.incidence.Edge) :
    N.data.incidence.edgeForm
        (proposition72SingleLayerEdgeEquiv M N layerM layerN allM allN same edge) =
      M.data.incidence.edgeForm edge := by
  by_cases empty : M.data.incidence.edgeForm edge = .emptyEnd
  · rw [proposition72SingleLayerEdgeEquiv_empty M N layerM layerN allM allN same ⟨edge, empty⟩]
    exact (proposition72SingleLayerEmptyEdgeEquiv M N layerM layerN same ⟨edge, empty⟩).2.trans empty.symm
  · obtain ⟨port, rfl⟩ := (M.data.incidence.edge_ne_emptyEnd_iff_exists_port
      M.wellFormed.linePathWellFormed edge).mp empty
    rw [proposition72SingleLayerEdgeEquiv_portEdge]
    exact proposition72SingleLayerPortEquiv_edgeForm M N layerM layerN allM allN
      (forestSame M N layerM layerN same) port

end
end Boltzmann.HardSphere
