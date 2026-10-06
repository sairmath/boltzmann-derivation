module

public import Boltzmann.Molecule.AllLineAtomPrefixOriginalLayers
public import Boltzmann.Molecule.AllLineAtomPrefixLinePath
public import Boltzmann.Molecule.InitialLink

/-!
# All original initial links on the actual all-line atom prefix

Locked source: arXiv:2408.07818v3, Definition 3.1(2)--(3) and
Definitions 3.5--3.6, printed pages 25--27. Every original particle line
has its unique bottom end, and an initial link is equivalently its
unordered pair of particle lines. The actual all-line raw prefix retains
the ENTIRE original line and link identity carriers. We transport each
original line pair through the actual target bottom-end equivalence;
no link is filtered out, including links on synthetic-empty lines.

The exact line-pair reader, endpoint-map injectivity and complete initial
link certificate are derived from the original molecule. Diagonal pairs,
shared endpoints, empty link carriers and empty selected atom sets are
retained. The lowest-layer-one condition is still indexed by an actual
link, so it is not imposed when the link carrier is empty.

The layer data have the FULL ORIGINAL bounds and line lifespans. This is
not Footnote 6's shortened layer convention. No equality of old and new
raw end edges, supplied target certificate, history oracle, prescribed
dynamics or physical-indicator identification is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Keep every original link identity and its exact unordered line pair,
using the actual target bottom end of each of those original lines. -/
def allLineAtomPrefixOriginalBoundsInitialLinkData
    (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected) :
    InitialLinkData (data.allLineAtomPrefixRawIncidence selected) where
  linkEnds link :=
    (data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).lineEnds.bottomEndPairEquivLinePair.symm
        (data.links.linkLines hWF.lineEndWellFormed link)

/-- The target line pair of each retained identity is exactly its original
line pair, without choosing or ordering representatives of `Sym2`. -/
theorem allLineAtomPrefixOriginalBoundsInitialLinkData_linkLines
    (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (link : data.incidence.Link) :
    (data.allLineAtomPrefixOriginalBoundsInitialLinkData hWF selected hclosed).linkLines
        (data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).lineEnds
        link = data.links.linkLines hWF.lineEndWellFormed link := by
  exact Equiv.apply_symm_apply _ _

/-- No two original link identities become equal after replacing their
endpoints by the actual target bottom ends of the same lines. -/
theorem allLineAtomPrefixOriginalBoundsInitialLinkData_linkEnds_injective
    (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected) :
    Function.Injective
      (data.allLineAtomPrefixOriginalBoundsInitialLinkData hWF selected hclosed).linkEnds := by
  intro first second equal
  have lineEqual := congrArg
    (data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).lineEnds.bottomEndPairEquivLinePair equal
  change
    (data.allLineAtomPrefixOriginalBoundsInitialLinkData hWF selected hclosed).linkLines
        (data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).lineEnds
        first =
      (data.allLineAtomPrefixOriginalBoundsInitialLinkData hWF selected hclosed).linkLines
        (data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).lineEnds
        second at lineEqual
  rw [data.allLineAtomPrefixOriginalBoundsInitialLinkData_linkLines,
    data.allLineAtomPrefixOriginalBoundsInitialLinkData_linkLines] at lineEqual
  exact hWF.linkEnds_injective
    (hWF.lineEndWellFormed.bottomEndPairEquivLinePair.injective lineEqual)

/-- Every transported endpoint still starts at layer one on its unchanged
original line; together with injectivity this gives the ENTIRE actual
initial-link certificate on the full original layer interval. -/
theorem allLineAtomPrefixOriginalBoundsInitialLinkData_wellFormed
    (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected) :
    (data.allLineAtomPrefixOriginalBoundsInitialLinkData hWF selected hclosed).WellFormed
      (data.allLineAtomPrefixOriginalBoundsLayerData selected) := by
  refine ⟨data.allLineAtomPrefixOriginalBoundsInitialLinkData_linkEnds_injective
    hWF selected hclosed, ?_, ?_⟩
  · intro link
    exact hWF.initialLinkWellFormed.ellLo_eq_one link
  · intro link endEdge incident
    have onTarget :=
      ((data.allLineAtomPrefixOriginalBoundsInitialLinkData hWF selected hclosed).lineIncident_iff_exists_end
          (data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).lineEnds
          link ((data.allLineAtomPrefixRawIncidence selected).lineOfEdge endEdge.1)).mpr
        ⟨endEdge, incident, rfl⟩
    change (data.allLineAtomPrefixRawIncidence selected).lineOfEdge endEdge.1 ∈
      (data.allLineAtomPrefixOriginalBoundsInitialLinkData hWF selected hclosed).linkLines
        (data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed).lineEnds
        link at onTarget
    rw [data.allLineAtomPrefixOriginalBoundsInitialLinkData_linkLines] at onTarget
    change (data.layers.startLayer
      ((data.allLineAtomPrefixRawIncidence selected).lineOfEdge endEdge.1)).1 = 1
    exact hWF.initialLinkWellFormed.startLayer_eq_one_of_lineIncident
      hWF.lineEndWellFormed onTarget

end

end Boltzmann.Molecule.MoleculeData
