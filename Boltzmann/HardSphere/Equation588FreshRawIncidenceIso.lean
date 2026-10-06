module

public import Boltzmann.HardSphere.Equation588FreshGlobalEdgeSlots

/-!
# Full raw-incidence isomorphism of fresh and original candidates

Source: every raw incidence field of Definition 3.1, printed pages
25--26; the merge before (5.88), printed pages 57--58, in the locked v3
paper.

The complete surviving-or-boundary port partition proves that total port
redirection commutes with the exact edge-slot equivalence. Both consumed
endpoint roles are retained. This completes the actual isomorphism of all
five raw identity carriers and every stored incidence map. No identity
carrier is replaced by its size, and no molecule layer, initial-link
endpoint, root-label, or quotient result is assumed as a field.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

theorem equation588FreshGlobalPortEdge_map
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (port : Equation588TaggedPort (equation588FreshSequence sequence hkernel)) :
    equation588GlobalPortEdge
        (equation588FreshTaggedPortEquiv sequence hkernel port) =
      equation588FreshGlobalEdgeSlotEquiv sequence hkernel
        (equation588GlobalPortEdge port) := by
  obtain ⟨partition, rfl⟩ :=
    (equation588TaggedPortEquivSurvivingOrBoundary
      (equation588FreshSequence sequence hkernel)).symm.surjective port
  rcases partition with surviving | boundary
  · change equation588GlobalPortEdge
        (equation588FreshTaggedPortEquiv sequence hkernel surviving.1) =
      equation588FreshGlobalEdgeSlotEquiv sequence hkernel
        (equation588GlobalPortEdge surviving.1)
    have oldSurvives : Equation588TaggedEdgeSurvives
        (equation588TaggedPortEdge sequence
          (equation588FreshTaggedPortEquiv sequence hkernel surviving.1)) := by
      rw [equation588FreshTaggedPortEquiv_edge]
      exact (equation588FreshTaggedEdge_survives_iff
        sequence hkernel _).mpr surviving.2
    rw [equation588GlobalPortEdge_of_survives _ oldSurvives,
      equation588GlobalPortEdge_of_survives _ surviving.2]
    rfl
  · change equation588GlobalPortEdge
        (equation588FreshTaggedPortEquiv sequence hkernel
          (equation588GlobalCompressionBoundaryPort boundary)) =
      equation588FreshGlobalEdgeSlotEquiv sequence hkernel
        (equation588GlobalPortEdge (equation588GlobalCompressionBoundaryPort boundary))
    rw [equation588FreshGlobalCompressionBoundaryPort sequence hkernel
      boundary.1 boundary.2, equation588GlobalPortEdge_boundaryPort,
      equation588GlobalPortEdge_boundaryPort]
    rfl

theorem equation588FreshCandidateRawPortEquiv_edge
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (port : (equation588CandidateRawIncidence
      (equation588FreshSequence sequence hkernel)).Port) :
    (equation588CandidateRawIncidence sequence).portEdge
        (equation588FreshCandidateRawPortEquiv sequence hkernel port) =
      equation588FreshCandidateRawEdgeEquiv sequence hkernel
        ((equation588CandidateRawIncidence
          (equation588FreshSequence sequence hkernel)).portEdge port) := by
  obtain ⟨tagged, rfl⟩ :=
    (equation588TaggedPortEquivIdentity
      (equation588FreshSequence sequence hkernel)).surjective port
  rw [equation588FreshCandidateRawPortEquiv_identity,
    equation588CandidateRawIncidence_portEdge_naming,
    equation588CandidateRawIncidence_portEdge_naming,
    equation588FreshCandidateRawEdgeEquiv_identity]
  exact congrArg (equation588GlobalEdgeSlotEquivIdentity sequence)
    (equation588FreshGlobalPortEdge_map sequence hkernel tagged)

def equation588FreshCandidateRawIncidenceIso
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    RawIncidenceIso
      (equation588CandidateRawIncidence (equation588FreshSequence sequence hkernel))
      (equation588CandidateRawIncidence sequence) where
  atomEquiv := equation588FreshCandidateRawAtomEquiv sequence hkernel
  edgeEquiv := equation588FreshCandidateRawEdgeEquiv sequence hkernel
  portEquiv := equation588FreshCandidateRawPortEquiv sequence hkernel
  lineEquiv := equation588FreshCandidateRawLineEquiv sequence hkernel
  linkEquiv := equation588FreshCandidateRawLinkEquiv sequence hkernel
  atomKind_map := equation588FreshCandidateRawAtomEquiv_kind sequence hkernel
  edgeForm_map := equation588FreshCandidateRawEdgeEquiv_edgeForm sequence hkernel
  portEdge_map := equation588FreshCandidateRawPortEquiv_edge sequence hkernel
  portAtom_map := equation588FreshCandidateRawPortEquiv_atom sequence hkernel
  portSide_map := equation588FreshCandidateRawPortEquiv_side sequence hkernel
  lineOfEdge_map := equation588FreshCandidateRawEdgeEquiv_lineOfEdge sequence hkernel

end

end Boltzmann.HardSphere
