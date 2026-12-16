module

public import Boltzmann.HardSphere.Equation588FreshRawIncidenceIso
public import Boltzmann.HardSphere.Equation588FreshLineLayers
public import Boltzmann.HardSphere.Equation588FreshInitialLinkLines
public import Boltzmann.Molecule.InitialLinkEndpointIsomorphism
public import Boltzmann.HardSphere.Equation588FreshInitialForest

/-!
# Full candidate compatibility under coherent freshening

Source: complete molecule structure and root-label equivalence in
Definitions 3.1 and 3.3, printed pages 25--26; source merging and the
prescribed root fiber after (5.88), printed pages 57--58, of the locked
arXiv:2408.07818v3 paper.

The actual five-carrier incidence isomorphism, exact atom and line layers,
finish sentinel, and complete unordered initial-link endpoints construct a
full MoleculeDataIso using only the required-label kernel. Initial ends
are recovered through the explicit bottom-end/line-pair equivalence, not
from support or label equality.

If the original candidate also has its full inherited-label kernel, actual
root-label transport gives a LabeledMoleculeIso. With the original literal
forest realization and terminal cap, the fresh and original forward
constructors are EQUAL in the exact prescribed root fiber. This equality
uses the displayed full isomorphism, not piecewise class equality or line
counts. The original full kernel is essential to form the compared labeled
candidate and is not silently derived from the weaker required kernel.

This proves compatibility for the specified coherent freshening only.
It is not arbitrary source-class representative independence, reverse
layer coverage, root-fiber enumeration, or the full (5.88) sum identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

def equation588FreshCandidateMoleculeDataIso
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    MoleculeDataIso
      (equation588CandidateMoleculeData (equation588FreshSequence sequence hkernel))
      (equation588CandidateMoleculeData sequence) where
  incidenceIso := equation588FreshCandidateRawIncidenceIso sequence hkernel
  bounds_eq := rfl
  atomLayer_map atom := congrArg Subtype.val
    (equation588FreshCandidateRawAtomEquiv_layer sequence hkernel atom)
  startLayer_map line := congrArg Subtype.val
    (equation588FreshCandidate_startLayer sequence hkernel line).symm
  finishLayer_map line :=
    (equation588FreshCandidate_finishLayer_exactCode sequence hkernel line).symm
  linkEnds_map link :=
    (RawIncidenceIso.linkEnds_map_iff_linkLines_map
      (equation588FreshCandidateRawIncidenceIso sequence hkernel)
      (equation588CandidateMoleculeData (equation588FreshSequence sequence hkernel)).links
      (equation588CandidateMoleculeData sequence).links
      (equation588CandidateMoleculeData_wellFormed
        (equation588FreshSequence sequence hkernel)).lineEndWellFormed
      (equation588CandidateMoleculeData_wellFormed sequence).lineEndWellFormed link).mpr
        (equation588FreshCandidate_linkLines_map sequence hkernel link)

@[simp] theorem equation588FreshCandidateMoleculeDataIso_incidenceIso
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    (equation588FreshCandidateMoleculeDataIso sequence hkernel).incidenceIso =
      equation588FreshCandidateRawIncidenceIso sequence hkernel := rfl

def equation588FreshCandidateLabeledMoleculeIsoOriginal
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (originalKernel : Equation588InheritedLabelKernelExact sequence) :
    LabeledMoleculeIso
      (equation588CandidateLabeledMolecule (equation588FreshSequence sequence hkernel)
        (equation588FreshSequence_inheritedLabelKernelExact sequence hkernel))
      (equation588CandidateLabeledMolecule sequence originalKernel) where
  dataIso := equation588FreshCandidateMoleculeDataIso sequence hkernel
  rootLabel_map line hroot :=
    (equation588FreshCandidate_rootLabel
      sequence hkernel originalKernel line hroot).symm

@[simp] theorem equation588FreshCandidateLabeledMoleculeIsoOriginal_dataIso
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (originalKernel : Equation588InheritedLabelKernelExact sequence) :
    (equation588FreshCandidateLabeledMoleculeIsoOriginal
      sequence hkernel originalKernel).dataIso =
      equation588FreshCandidateMoleculeDataIso sequence hkernel := rfl

theorem equation588FreshCandidateSourceExactFRootFiberOfLiteralInitialForest_eq_original
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (originalKernel : Equation588InheritedLabelKernelExact sequence)
    (hterminal : H.card ≤ parameters.A ell.1)
    (forest : Equation571InitialForestSummand
      (sequence.roots (equation588ZeroRootIndex ell)))
    (identification : forest.Realizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1) :
    equation588FreshCandidateSourceExactFRootFiberOfLiteralInitialForest
        sequence hkernel hterminal forest identification =
      equation588CandidateSourceExactFRootFiberOfLiteralInitialForest
        sequence originalKernel hterminal forest identification := by
  apply Subtype.ext
  exact Quotient.sound
    ⟨equation588FreshCandidateLabeledMoleculeIsoOriginal
      sequence hkernel originalKernel⟩

end

end Boltzmann.HardSphere
