module

public import Boltzmann.Molecule.Definition83GeneralCutLayers
public import Boltzmann.Molecule.Cutting.ToyCutLinkData
public import Boltzmann.Molecule.Core

/-!
# Actual layered and linked general-cut molecule

The incidence and layers are the independently constructed endpoint-exact
general cut. Every ORIGINAL initial-link identity and unordered endpoint
pair is retained through the exact original-bottom-end embedding. In
particular, links crossing the selected atom partition are not discarded.

The full implemented core well-formedness certificate is DERIVED from the
original certificate. No output path, arity, acyclicity, layer or link
certificate is a premise. This whole molecule has not yet been identified
with a disjoint union of separately linked free/fixed outputs; component
selection and all prescribed-variable/operator bridges remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.GeneralCutData

open RawIncidence.OvSegment
open GeneralCutLinePath GeneralCutInheritedEnds GeneralCutLayers

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
variable (selection : Finset data.incidence.Atom)

/-- Every original link identity remains literal; only its bottom ends are
sent to their independently constructed inherited copies. -/
def generalCutLinks : InitialLinkData
    (generalCutIncidence wellFormed.linePathWellFormed wellFormed.parentAcyclic selection) :=
  data.links.toyCutTransport (Equiv.refl data.incidence.Link)
    (generalCutBottomEndEmbedding wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection)

/-- Exact unordered endpoint-pair transport, including diagonal pairs and
links crossing the free/fixed atom partition. -/
theorem generalCutLinks_linkEnds (link : data.incidence.Link) :
    (generalCutLinks data wellFormed selection).linkEnds link =
      Sym2.map (generalCutBottomEndEmbedding wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection) (data.links.linkEnds link) := rfl

/-- Actual initial-link well-formedness from unchanged original endpoint
start layers and the unchanged lower layer bound. -/
theorem generalCutLinks_wellFormed :
    (generalCutLinks data wellFormed selection).WellFormed
      (generalCutLayers wellFormed.linePathWellFormed wellFormed.parentAcyclic
        selection data.layers) := by
  apply InitialLinkData.toyCutTransport_wellFormed
    (N := generalCutIncidence wellFormed.linePathWellFormed wellFormed.parentAcyclic selection)
    data.links
    (Equiv.refl data.incidence.Link)
    (generalCutBottomEndEmbedding wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection)
    data.layers
    (generalCutLayers wellFormed.linePathWellFormed wellFormed.parentAcyclic
      selection data.layers) wellFormed.initialLinkWellFormed rfl
  intro edge
  exact congrArg Subtype.val (generalCutLayers_start_retained
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection data.layers edge)

/-- The actual whole general cut, with its own connected lines, endpoint
layers and every original initial link. -/
def generalCutData : MoleculeData where
  incidence := generalCutIncidence wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection
  layers := generalCutLayers wellFormed.linePathWellFormed wellFormed.parentAcyclic
    selection data.layers
  links := generalCutLinks data wellFormed selection

/-- Construct all implemented Definition 3.1 core fields for the actual cut
from the source's core certificate, with no output-field assumptions. -/
theorem generalCutData_wellFormed : (generalCutData data wellFormed selection).WellFormed where
  linePathWellFormed := generalCutIncidence_linePathWellFormed
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
  atomsHaveTwoTopPorts := wellFormed.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts := wellFormed.atomsHaveTwoBottomPorts
  parentAcyclic := generalCutIncidence_parentAcyclic
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
  layerWellFormed := generalCutLayers_wellFormed wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection data.layers wellFormed.layerWellFormed
  initialLinkWellFormed := generalCutLinks_wellFormed data wellFormed selection

/-- Every original atom retains its physical layer exactly. -/
theorem generalCutData_atomLayer (atom : data.incidence.Atom) :
    (generalCutData data wellFormed selection).layers.atomLayer atom =
      data.layers.atomLayer atom := rfl

/-- Layer bounds and hence the physical-layer carrier remain original. -/
theorem generalCutData_bounds :
    (generalCutData data wellFormed selection).layers.bounds = data.layers.bounds := rfl

end
end Boltzmann.Molecule.MoleculeData.GeneralCutData
