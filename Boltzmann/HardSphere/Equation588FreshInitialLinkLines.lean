module

public import Boltzmann.HardSphere.Equation588FreshTaggedCarriers
public import Boltzmann.HardSphere.Equation588CandidateInitialLinkGraphEquiv

/-!
# Complete initial-link line-pair transport after freshening

Source: Definition 3.1(3), printed page 26, and the initial links in the
merge following (5.88), printed page 58, of the locked v3 paper.

The implemented link equivalence retains its actual first-piece raw link
through the explicit tagged-link bridge. The implemented line equivalence
commutes with the exact first-piece projection. Together these transport
every full unordered initial-link line pair, without using labels, forest
support equality, or a cardinality argument. The required-label kernel is
the only freshening premise here; original inherited labels are not needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

theorem equation588FreshCandidateRawLinkEquiv_firstPieceLink
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (link : (equation588CandidateRawIncidence
      (equation588FreshSequence sequence hkernel)).Link) :
    equation588CandidateRawLinkEquivFirstPieceLink sequence
        (equation588FreshCandidateRawLinkEquiv sequence hkernel link) =
      equation588CandidateRawLinkEquivFirstPieceLink
        (equation588FreshSequence sequence hkernel) link := by
  obtain ⟨tagged, rfl⟩ :=
    (equation588TaggedLinkEquivIdentity
      (equation588FreshSequence sequence hkernel)).surjective link
  rw [equation588FreshCandidateRawLinkEquiv_identity]
  simp only [equation588CandidateRawLinkEquivFirstPieceLink]
  rfl

theorem equation588FreshCandidateRawLineEquiv_firstPieceLine
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    equation588FreshCandidateRawLineEquiv sequence hkernel
        (equation588FirstPieceLineToCandidateRaw
          (equation588FreshSequence sequence hkernel) line) =
      equation588FirstPieceLineToCandidateRaw sequence line :=
  equation588FreshCandidateRawLineEquiv_pieceLine sequence hkernel
    (equation588FirstPositiveLayer ell) line

theorem equation588FreshCandidate_linkLines_map
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (link : (equation588CandidateRawIncidence
      (equation588FreshSequence sequence hkernel)).Link) :
    (equation588CandidateMoleculeData sequence).links.linkLines
        (equation588CandidateMoleculeData_wellFormed sequence).lineEndWellFormed
        (equation588FreshCandidateRawLinkEquiv sequence hkernel link) =
      Sym2.map (equation588FreshCandidateRawLineEquiv sequence hkernel)
        ((equation588CandidateMoleculeData
          (equation588FreshSequence sequence hkernel)).links.linkLines
            (equation588CandidateMoleculeData_wellFormed
              (equation588FreshSequence sequence hkernel)).lineEndWellFormed link) := by
  rw [equation588Candidate_linkLines, equation588Candidate_linkLines,
    equation588FreshCandidateRawLinkEquiv_firstPieceLink, Sym2.map_map]
  congr 1
  funext line
  exact (equation588FreshCandidateRawLineEquiv_firstPieceLine
    sequence hkernel line).symm

end

end Boltzmann.HardSphere
