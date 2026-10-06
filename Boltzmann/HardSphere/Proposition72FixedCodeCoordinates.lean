module

public import Boltzmann.HardSphere.Proposition72CanonicalIncidenceCoordinates
public import Boltzmann.Molecule.LayerCutInitialLinkEndpoints

/-!
# Actual root and initial-link coordinates in a fixed incidence-code fiber

The coordinate carrier depends only on the realized incidence code. Every
presentation in that fiber is mapped to its one fixed representative by the
proved actual decoder. Root subsets and complete unordered initial-link
pairs are read through that same line map. Original link identities are
recovered injectively, using existing endpoint-pair well-formedness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

/-- Actual presentations of one fixed counted incidence code. -/
abbrev Proposition72PresentationOfCode (code : Proposition72RealizedIncidenceCode) :=
  {presentation : Proposition72SingleLayerPresentation // presentation.incidenceCode = code.1}

namespace Proposition72PresentationOfCode

variable {code : Proposition72RealizedIncidenceCode}

/-- The actual primitive decoder into the common fixed representative. -/
def primitive (presentation : Proposition72PresentationOfCode code) :
    LocalPortIncidenceEquiv presentation.1.molecule.data.incidence
      code.presentation.molecule.data.incidence :=
  proposition72SingleLayerLocalPortIncidenceEquiv presentation.1.molecule
    code.presentation.molecule presentation.1.layer code.presentation.layer
    presentation.1.allAtoms code.presentation.allAtoms
    (presentation.2.trans code.presentation_code.symm)

/-- The complete original line decoder into the same common carrier. -/
def lines (presentation : Proposition72PresentationOfCode code) :
    presentation.1.molecule.data.incidence.Line ≃ code.Line :=
  (primitive presentation).lineEquiv presentation.1.molecule.wellFormed.linePathWellFormed
    code.presentation.molecule.wellFormed.linePathWellFormed

/-- Every original edge reads its owner in the common line coordinates. -/
theorem lines_owner (presentation : Proposition72PresentationOfCode code)
    (edge : presentation.1.molecule.data.incidence.Edge) :
    presentation.lines (presentation.1.molecule.data.incidence.lineOfEdge edge) =
      code.presentation.molecule.data.incidence.lineOfEdge (presentation.primitive.edgeEquiv edge) :=
  presentation.primitive.lineEquiv_lineOfEdge
    presentation.1.molecule.wellFormed.linePathWellFormed
    code.presentation.molecule.wellFormed.linePathWellFormed edge

/-- The common atom coordinate retains its actual original C/O kind. -/
theorem primitive_kind (presentation : Proposition72PresentationOfCode code)
    (atom : presentation.1.molecule.data.incidence.Atom) :
    code.presentation.molecule.data.incidence.atomKind (presentation.primitive.atomEquiv atom) =
      presentation.1.molecule.data.incidence.atomKind atom :=
  proposition72DecoratedLayerPortEquiv_kind presentation.1.molecule code.presentation.molecule
    presentation.1.layer code.presentation.layer
    (proposition72ExtraCode_colored_eq presentation.1.molecule code.presentation.molecule
      presentation.1.layer code.presentation.layer
      (proposition72SingleLayerIncidenceCode_forest presentation.1.molecule
        code.presentation.molecule presentation.1.layer code.presentation.layer
        (presentation.2.trans code.presentation_code.symm)))
    (proposition72AllLayerAtomEquiv presentation.1.molecule presentation.1.layer
      presentation.1.allAtoms atom)

/-- The common edge coordinate retains every original edge form. -/
theorem primitive_form (presentation : Proposition72PresentationOfCode code)
    (edge : presentation.1.molecule.data.incidence.Edge) :
    code.presentation.molecule.data.incidence.edgeForm (presentation.primitive.edgeEquiv edge) =
      presentation.1.molecule.data.incidence.edgeForm edge :=
  proposition72SingleLayerEdgeEquiv_edgeForm presentation.1.molecule code.presentation.molecule
    presentation.1.layer code.presentation.layer presentation.1.allAtoms
    code.presentation.allAtoms (presentation.2.trans code.presentation_code.symm) edge

/-- Root marks occupy an actual subset of the common complete line carrier. -/
def roots (presentation : Proposition72PresentationOfCode code) : Finset code.Line :=
  presentation.1.molecule.data.layers.rootLines.image presentation.lines

/-- The coordinate root subset has exactly the original root cardinality. -/
theorem roots_card (presentation : Proposition72PresentationOfCode code) :
    presentation.roots.card = presentation.1.molecule.data.layers.rootLines.card :=
  Finset.card_image_of_injective _ presentation.lines.injective

/-- Read a complete unordered original initial-link pair in common line
coordinates. This retains diagonal pairs and shared endpoints. -/
def linkPair (presentation : Proposition72PresentationOfCode code)
    (link : presentation.1.molecule.data.incidence.Link) : Sym2 code.Line :=
  Sym2.map presentation.lines
    (presentation.1.molecule.data.links.linkLines
      presentation.1.molecule.wellFormed.lineEndWellFormed link)

/-- No original link identity is collapsed by the pair coordinates. -/
theorem linkPair_injective (presentation : Proposition72PresentationOfCode code) :
    Function.Injective presentation.linkPair :=
  (Sym2.map.injective presentation.lines.injective).comp
    (presentation.1.molecule.data.links.linkLines_injective
      presentation.1.molecule.wellFormed.lineEndWellFormed
      presentation.1.molecule.wellFormed.initialLinkWellFormed.linkEnds_injective)

/-- The complete initial-link pair set in the common coordinate carrier. -/
def links (presentation : Proposition72PresentationOfCode code) : Finset (Sym2 code.Line) :=
  Finset.univ.image presentation.linkPair

/-- Every original link is exactly one member of the stored pair set. -/
def linkCoordinates (presentation : Proposition72PresentationOfCode code) :
    presentation.1.molecule.data.incidence.Link ≃ presentation.links :=
  Equiv.ofBijective
    (fun link => ⟨presentation.linkPair link, Finset.mem_image.mpr ⟨link, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ same => presentation.linkPair_injective (congrArg Subtype.val same), by
      rintro ⟨pair, member⟩
      obtain ⟨link, _, same⟩ := Finset.mem_image.mp member
      exact ⟨link, Subtype.ext same⟩⟩

/-- The initial-link coordinate set has the exact original link count. -/
theorem links_card (presentation : Proposition72PresentationOfCode code) :
    presentation.links.card = presentation.1.molecule.data.incidence.linkCount := by
  rw [← Fintype.card_coe, ← Fintype.card_congr presentation.linkCoordinates, Identity.card]

end Proposition72PresentationOfCode

/-- Each actual single-layer presentation lies in its own realized fiber. -/
def Proposition72SingleLayerPresentation.inCodeFiber (presentation : Proposition72SingleLayerPresentation) :
    Proposition72PresentationOfCode presentation.realizedCode := ⟨presentation, rfl⟩

end
end Boltzmann.HardSphere
