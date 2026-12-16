module

public import Boltzmann.HardSphere.Proposition72SingleLayerLineDecoding
public import Boltzmann.HardSphere.ExactDefinition320RawCarrierBounds

/-!
# The complete original line decoder on the existing actual temporal cuts

Apply the proved single-layer construction to the already committed actual
cut molecule and its sole physical layer. Its all-atom premise follows
from the existing sole-layer theorem. Thus all atom, port, edge and line
maps are constructed from actual cut-code equality, including induced
empty lines. Crossing bonds use their actual cut-end forms. This supplies
the complete line maps needed for the adjacent-cut matching decoder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

/-- All original atoms of the actual cut belong to its sole physical layer. -/
theorem proposition72ActualCut_allAtoms (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (atom : (M.layerCut layer).data.incidence.Atom) :
    atom ∈ (M.layerCut layer).data.layers.atomsAt (M.data.layerCutSoleLayer layer) :=
  ((M.layerCut layer).data.layers.mem_atomsAt _ _).mpr (M.layerCut_atomLayer_eq_soleLayer layer atom)

/-- Read the complete incidence code from the actual one-layer cut. -/
def proposition72ActualCutIncidenceCode (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :=
  proposition72ActualSingleLayerIncidenceCode (M.layerCut layer) (M.data.layerCutSoleLayer layer)

variable (M N : LabeledMolecule)
variable (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
variable (same : proposition72ActualCutIncidenceCode M layerM =
  proposition72ActualCutIncidenceCode N layerN)

/-- Actual cut-code equality constructs complete primitive maps and every
required local incidence and pairing law, with no extra recovery premise. -/
def proposition72ActualCutLocalPortIncidenceEquiv :
    LocalPortIncidenceEquiv (M.layerCut layerM).data.incidence (N.layerCut layerN).data.incidence :=
  proposition72SingleLayerLocalPortIncidenceEquiv (M.layerCut layerM) (N.layerCut layerN)
    (M.data.layerCutSoleLayer layerM) (N.data.layerCutSoleLayer layerN)
    (proposition72ActualCut_allAtoms M layerM) (proposition72ActualCut_allAtoms N layerN) same

/-- Recover all particle lines of both actual cuts, including every
original or induced empty line in those cuts. -/
def proposition72ActualCutLineEquiv :
    (M.layerCut layerM).data.incidence.Line ≃ (N.layerCut layerN).data.incidence.Line :=
  proposition72SingleLayerLineEquiv (M.layerCut layerM) (N.layerCut layerN)
    (M.data.layerCutSoleLayer layerM) (N.data.layerCutSoleLayer layerN)
    (proposition72ActualCut_allAtoms M layerM) (proposition72ActualCut_allAtoms N layerN) same

/-- The complete actual cut line map has the exact original edge-owner
readback, retaining all empty edges as well as atomic ports. -/
theorem proposition72ActualCutLineEquiv_owner
    (edge : (M.layerCut layerM).data.incidence.Edge) :
    proposition72ActualCutLineEquiv M N layerM layerN same
        ((M.layerCut layerM).data.incidence.lineOfEdge edge) =
      (N.layerCut layerN).data.incidence.lineOfEdge
        ((proposition72ActualCutLocalPortIncidenceEquiv M N layerM layerN same).edgeEquiv edge) :=
  proposition72SingleLayerLineEquiv_owner (M.layerCut layerM) (N.layerCut layerN)
    (M.data.layerCutSoleLayer layerM) (N.data.layerCutSoleLayer layerN)
    (proposition72ActualCut_allAtoms M layerM) (proposition72ActualCut_allAtoms N layerN) same edge

end
end Boltzmann.HardSphere
