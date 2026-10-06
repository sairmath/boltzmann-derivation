module

public import Boltzmann.HardSphere.Proposition72ActualCutEndDecoding

/-!
# Canonical line coordinates determined by the actual incidence code

Choose one actual one-layer presentation for each realized incidence code.
The already proved actual decoder maps every presentation of that code to
its fixed representative. This gives one complete finite line carrier
depending only on the code, with exact original edge-owner readback and
unchanged line cardinality. Root subsets and later matching/link data can
therefore be counted on a common code-dependent carrier. No extra code
coordinate or representative count is introduced by this fixed choice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- An actual molecule whose complete atom carrier lies in the selected
layer. This includes every existing actual temporal cut. -/
structure Proposition72SingleLayerPresentation where
  molecule : LabeledMolecule
  layer : AtomLayer molecule.data.layers.bounds
  allAtoms : ∀ atom, atom ∈ molecule.data.layers.atomsAt layer

/-- The actual incidence code of this complete one-layer presentation. -/
def Proposition72SingleLayerPresentation.incidenceCode (presentation : Proposition72SingleLayerPresentation) :=
  proposition72ActualSingleLayerIncidenceCode presentation.molecule presentation.layer

/-- Restrict the existing code carrier only to codes actually realized by
a complete one-layer presentation; no extra data enters the code itself. -/
abbrev Proposition72RealizedIncidenceCode :=
  {code : SlotForestShape.SizedWithExtraBonds Proposition72AtomDecoration 4 × ℕ //
    ∃ presentation : Proposition72SingleLayerPresentation, presentation.incidenceCode = code}

/-- One fixed actual presentation for each realized code. -/
def Proposition72RealizedIncidenceCode.presentation (code : Proposition72RealizedIncidenceCode) :
    Proposition72SingleLayerPresentation := Classical.choose code.2

/-- The fixed presentation has exactly its designated code. -/
theorem Proposition72RealizedIncidenceCode.presentation_code (code : Proposition72RealizedIncidenceCode) :
    code.presentation.incidenceCode = code.1 := Classical.choose_spec code.2

/-- All lines of the fixed presentation, including every empty line.
The carrier depends only on the counted incidence code. -/
abbrev Proposition72RealizedIncidenceCode.Line (code : Proposition72RealizedIncidenceCode) :=
  code.presentation.molecule.data.incidence.Line

/-- Every actual presentation supplies its own realization witness. -/
def Proposition72SingleLayerPresentation.realizedCode (presentation : Proposition72SingleLayerPresentation) :
    Proposition72RealizedIncidenceCode := ⟨presentation.incidenceCode, ⟨presentation, rfl⟩⟩

/-- Actual code equality constructs the primitive coordinate maps to the
fixed representative, with all local incidence laws already proved. -/
def Proposition72SingleLayerPresentation.primitiveCoordinates (presentation : Proposition72SingleLayerPresentation) :
    LocalPortIncidenceEquiv presentation.molecule.data.incidence
      presentation.realizedCode.presentation.molecule.data.incidence :=
  proposition72SingleLayerLocalPortIncidenceEquiv presentation.molecule
    presentation.realizedCode.presentation.molecule presentation.layer
    presentation.realizedCode.presentation.layer presentation.allAtoms
    presentation.realizedCode.presentation.allAtoms
    presentation.realizedCode.presentation_code.symm

/-- Every original line has precisely one common code-dependent coordinate,
through the actual decoded edge/port/serial construction. -/
def Proposition72SingleLayerPresentation.lineCoordinates (presentation : Proposition72SingleLayerPresentation) :
    presentation.molecule.data.incidence.Line ≃ presentation.realizedCode.Line :=
  proposition72SingleLayerLineEquiv presentation.molecule
    presentation.realizedCode.presentation.molecule presentation.layer
    presentation.realizedCode.presentation.layer presentation.allAtoms
    presentation.realizedCode.presentation.allAtoms
    presentation.realizedCode.presentation_code.symm

/-- Line coordinates read the SAME decoded original edge owner, including
original empty edges, and are not arbitrary cardinality bijections. -/
theorem Proposition72SingleLayerPresentation.lineCoordinates_owner
    (presentation : Proposition72SingleLayerPresentation)
    (edge : presentation.molecule.data.incidence.Edge) :
    presentation.lineCoordinates (presentation.molecule.data.incidence.lineOfEdge edge) =
      presentation.realizedCode.presentation.molecule.data.incidence.lineOfEdge
        (presentation.primitiveCoordinates.edgeEquiv edge) :=
  proposition72SingleLayerLineEquiv_owner presentation.molecule
    presentation.realizedCode.presentation.molecule presentation.layer
    presentation.realizedCode.presentation.layer presentation.allAtoms
    presentation.realizedCode.presentation.allAtoms
    presentation.realizedCode.presentation_code.symm edge

/-- The common line coordinate carrier has exactly the original complete
line count, with neither hidden extra lines nor a missing empty-line fiber. -/
theorem Proposition72SingleLayerPresentation.lineCoordinates_card
    (presentation : Proposition72SingleLayerPresentation) :
    Fintype.card presentation.realizedCode.Line = presentation.molecule.data.incidence.lineCount := by
  rw [← Fintype.card_congr presentation.lineCoordinates, Identity.card]

/-- Root status is recorded as an actual subset of the common line
coordinates, independently of the incidence representative's own roots. -/
def Proposition72SingleLayerPresentation.rootCoordinates (presentation : Proposition72SingleLayerPresentation) :
    Finset presentation.realizedCode.Line :=
  presentation.molecule.data.layers.rootLines.image presentation.lineCoordinates

/-- The stored root subset retains exactly the original number of roots. -/
theorem Proposition72SingleLayerPresentation.rootCoordinates_card
    (presentation : Proposition72SingleLayerPresentation) :
    presentation.rootCoordinates.card = presentation.molecule.data.layers.rootLines.card :=
  Finset.card_image_of_injective _ presentation.lineCoordinates.injective

/-- The existing actual temporal cut is an actual full one-layer
presentation, using the already proved sole-layer membership. -/
def proposition72ActualCutPresentation (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) : Proposition72SingleLayerPresentation :=
  ⟨M.layerCut layer, M.data.layerCutSoleLayer layer, proposition72ActualCut_allAtoms M layer⟩

/-- The common coordinate construction uses the SAME actual cut incidence
code as the preceding decoder and bounded empty-count reader. -/
theorem proposition72ActualCutPresentation_code (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (proposition72ActualCutPresentation M layer).incidenceCode =
      proposition72ActualCutIncidenceCode M layer := rfl

end
end Boltzmann.HardSphere
