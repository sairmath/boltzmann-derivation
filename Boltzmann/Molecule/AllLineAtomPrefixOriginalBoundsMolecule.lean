module

public import Boltzmann.Molecule.AllLineAtomPrefixInitialLinks
public import Boltzmann.Molecule.AllLineAtomPrefixHistoryFreeContinuation

/-!
# The complete actual all-line prefix on the FULL ORIGINAL layer bounds

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.8, printed
pages 25--28, and Definition 8.1(3), pages 67--68. The actual finite
incidence prefix is completed with the ORIGINAL layer interval and every
original line's start and finish layers, including the root sentinel.
All original unordered initial links are transported to the target's
actual bottom ends through the proved bottom-end/line bijection.

Every field of the existing MoleculeData.WellFormed certificate is
derived: full line paths, both atom-side valences, parent acyclicity,
both layer conditions and all three initial-link conditions. No target
certificate, layer alignment or link correspondence is assumed.

The trajectory assembled from this COMPLETE molecule still equals the
actual original closed history followed by incoming terminal free
continuation under exact source strict-past selection. All original
particles remain, including empty lines, and terminal zero is allowed.

This is an ORIGINAL-BOUNDS completion, not the shortened layer convention
of Definitions 3.15--3.17 and Footnote 6, pages 29--30. It supplies no
new terminal band, local renumbering, prefix associated reduction,
governing oracle or prescribed-dynamics/physical-indicator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Complete the actual all-line prefix using the ORIGINAL layer bounds,
lifespans and complete unordered initial-link collection. -/
def allLineAtomPrefixOriginalBoundsMolecule (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected) :
    MoleculeData where
  incidence := data.allLineAtomPrefixRawIncidence selected
  layers := data.allLineAtomPrefixOriginalBoundsLayerData selected
  links := data.allLineAtomPrefixOriginalBoundsInitialLinkData hWF selected hclosed

/-- All six core well-formedness fields hold for the actual completed
original-bounds molecule, without a supplied target certificate. -/
theorem allLineAtomPrefixOriginalBoundsMolecule_wellFormed
    (data : MoleculeData) (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected) :
    (data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed).WellFormed where
  linePathWellFormed := data.allLineAtomPrefixRawIncidence_linePathWellFormed hWF selected hclosed
  atomsHaveTwoTopPorts :=
    (data.allLineAtomPrefixRawIncidence_arityWellFormed hWF selected).2.2.2.1
  atomsHaveTwoBottomPorts :=
    (data.allLineAtomPrefixRawIncidence_arityWellFormed hWF selected).2.2.2.2
  parentAcyclic := data.allLineAtomPrefixRawIncidence_parentAcyclic selected hWF.parentAcyclic
  layerWellFormed := data.allLineAtomPrefixOriginalBoundsLayerData_wellFormed selected hWF.layerWellFormed
  initialLinkWellFormed := data.allLineAtomPrefixOriginalBoundsInitialLinkData_wellFormed
    hWF selected hclosed

/-- The COMPLETE original-bounds molecule's actual assembly is the literal
closed original history with its incoming terminal free continuation. -/
theorem allLineAtomPrefixOriginalBoundsMolecule_assembled_history
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (labels : NormalizedLineLabeling data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (terminal : ℝ≥0)
    (selection : ∀ atom, atom ∈ selected ↔ state.2 atom < (terminal : ℝ)) :
    (data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed).linePathWellFormed.definition73AssembledTrajectory
          labels
          (data.allLineAtomPrefixRealAssociatedState hWF selected state).1
          (data.allLineAtomPrefixRealAssociatedState hWF selected state).2 =
      historyFreeContinuation (restrictTrajectory
        (hWF.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2)
        terminal) :=
  data.allLineAtomPrefixAssembledTrajectory_eq_historyFreeContinuation
    hWF selected hclosed labels state terminal selection

end

end Boltzmann.Molecule.MoleculeData
