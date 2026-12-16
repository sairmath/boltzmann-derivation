module

public import Boltzmann.HardSphere.Proposition72ActualCutLineDecoding
public import Boltzmann.Molecule.LocalPortIncidenceEnds

/-!
# Actual cut-code decoding retains atom kinds, edge forms and both line ends

The actual code supplies each local preservation law. The complete decoded
line map consequently carries its exact original bottom and top edges to
the corresponding target ends, including all induced empty lines. These
are the precise end identities needed for existing adjacent-cut merging.
Initial-link pairs and layer root marks remain separate code coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

variable (M N : LabeledMolecule)
variable (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
variable (same : proposition72ActualCutIncidenceCode M layerM =
  proposition72ActualCutIncidenceCode N layerN)

/-- The actual decoded cut atom retains its original C/O kind. -/
theorem proposition72ActualCutLocalPortIncidenceEquiv_kind
    (atom : (M.layerCut layerM).data.incidence.Atom) :
    (N.layerCut layerN).data.incidence.atomKind
        ((proposition72ActualCutLocalPortIncidenceEquiv M N layerM layerN same).atomEquiv atom) =
      (M.layerCut layerM).data.incidence.atomKind atom :=
  proposition72DecoratedLayerPortEquiv_kind (M.layerCut layerM) (N.layerCut layerN)
    (M.data.layerCutSoleLayer layerM) (N.data.layerCutSoleLayer layerN)
    (proposition72ExtraCode_colored_eq (M.layerCut layerM) (N.layerCut layerN)
      (M.data.layerCutSoleLayer layerM) (N.data.layerCutSoleLayer layerN)
      (proposition72SingleLayerIncidenceCode_forest (M.layerCut layerM) (N.layerCut layerN)
        (M.data.layerCutSoleLayer layerM) (N.data.layerCutSoleLayer layerN) same))
    (proposition72AllLayerAtomEquiv (M.layerCut layerM) (M.data.layerCutSoleLayer layerM)
      (proposition72ActualCut_allAtoms M layerM) atom)

/-- Every original actual-cut edge retains its true bond/free/fixed/empty
form under the same complete decoder that recovers its owner. -/
theorem proposition72ActualCutLocalPortIncidenceEquiv_form
    (edge : (M.layerCut layerM).data.incidence.Edge) :
    (N.layerCut layerN).data.incidence.edgeForm
        ((proposition72ActualCutLocalPortIncidenceEquiv M N layerM layerN same).edgeEquiv edge) =
      (M.layerCut layerM).data.incidence.edgeForm edge :=
  proposition72SingleLayerEdgeEquiv_edgeForm (M.layerCut layerM) (N.layerCut layerN)
    (M.data.layerCutSoleLayer layerM) (N.data.layerCutSoleLayer layerN)
    (proposition72ActualCut_allAtoms M layerM) (proposition72ActualCut_allAtoms N layerN) same edge

/-- The exact original bottom end of each actual cut line is retained by
the decoder, including the empty edge when the cut line has no atom. -/
theorem proposition72ActualCutLineEquiv_bottomEnd
    (line : (M.layerCut layerM).data.incidence.Line) :
    (proposition72ActualCutLocalPortIncidenceEquiv M N layerM layerN same).edgeEquiv
        ((M.layerCut layerM).wellFormed.lineEndWellFormed.bottomEndOf line).1 =
      ((N.layerCut layerN).wellFormed.lineEndWellFormed.bottomEndOf
        (proposition72ActualCutLineEquiv M N layerM layerN same line)).1 :=
  (proposition72ActualCutLocalPortIncidenceEquiv M N layerM layerN same).bottomEndOf_map
    (proposition72ActualCutLocalPortIncidenceEquiv_form M N layerM layerN same)
    (M.layerCut layerM).wellFormed.linePathWellFormed
    (N.layerCut layerN).wellFormed.linePathWellFormed line

/-- The exact original top end of each actual cut line is retained by
the same decoder; this is the same edge as its bottom end for empty lines. -/
theorem proposition72ActualCutLineEquiv_topEnd
    (line : (M.layerCut layerM).data.incidence.Line) :
    (proposition72ActualCutLocalPortIncidenceEquiv M N layerM layerN same).edgeEquiv
        ((M.layerCut layerM).wellFormed.lineEndWellFormed.topEndOf line).1 =
      ((N.layerCut layerN).wellFormed.lineEndWellFormed.topEndOf
        (proposition72ActualCutLineEquiv M N layerM layerN same line)).1 :=
  (proposition72ActualCutLocalPortIncidenceEquiv M N layerM layerN same).topEndOf_map
    (proposition72ActualCutLocalPortIncidenceEquiv_form M N layerM layerN same)
    (M.layerCut layerM).wellFormed.linePathWellFormed
    (N.layerCut layerN).wellFormed.linePathWellFormed line

end
end Boltzmann.HardSphere
