module

public import Boltzmann.HardSphere.Section5TerminalAnchoredRegularSequence
public import Boltzmann.HardSphere.Section5Equation588CoherentInterfaces

/-!
# Genuine coherent interfaces survive terminal anchoring

Terminal anchoring keeps every piece datum and the actual adjacent line
matching. Thus the original coherent piece maps induce a complete labeled
isomorphism of the existing inherited-label candidates of the anchored
sequences. No original label kernel or consumed-free condition is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5TerminalAnchoredCoherentIso
open Boltzmann.Molecule Section5Equation588 Section5TerminalAnchoredRegularSequence
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Anchoring itself is coherent by identity on each actual molecule datum;
the unchanged interface participants and terminal labels are theorems. -/
def anchoring (source : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    CoherentIso source (anchoredSequence source) where
  pieceIso piece := MoleculeDataIso.refl (source.pieces piece).1.data
  compatible current next adjacent line := by
    exact ((Section15StructuralSequence.ofRegular source).terminalAnchoredSequence_interfaceLineEquiv
      current next adjacent line).symm
  terminalRootLabel line _ := by
    change ((anchoredSequence source).pieces (equation587TerminalPositiveLayer ell)).1.labels line = _
    rw [anchoredSequence_terminal_labels]
    rfl

/-- Any actual coherent change of original pieces remains coherent after
both sequences receive their derived terminal-anchored labelings. -/
def anchored {source target : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (iso : CoherentIso source target) :
    CoherentIso (anchoredSequence source) (anchoredSequence target) :=
  (anchoring source).symm.trans (iso.trans (anchoring target))

/-- A complete Definition-3.3 isomorphism of the exact candidates used by
the original-source realization, including the actual end and link data. -/
def candidateIso {source target : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (iso : CoherentIso source target) :
    LabeledMoleculeIso
      (equation588CandidateLabeledMolecule (anchoredSequence source)
        (anchoredSequence_inheritedLabelKernel source))
      (equation588CandidateLabeledMolecule (anchoredSequence target)
        (anchoredSequence_inheritedLabelKernel target)) :=
  (candidateIsoOfInheritedKernel (anchoredSequence source)
    (anchoredSequence_inheritedLabelKernel source)).symm.trans
      ((anchored iso).candidateIso.trans
        (candidateIsoOfInheritedKernel (anchoredSequence target)
          (anchoredSequence_inheritedLabelKernel target)))

end
end Boltzmann.HardSphere.Section5TerminalAnchoredCoherentIso
