module

public import Boltzmann.HardSphere.Equation588PiecewiseGlobalEdgeSlots
public import Boltzmann.HardSphere.Equation588PiecewiseRawCarriers

/-!
# Full raw-incidence naturality under compatible actual piece maps

Source: every raw incidence field in Definition 3.1, printed pages 25--26;
the complete same-line end merge before (5.88), pages 57--58 with Figure 11,
of the locked arXiv:2408.07818v3 paper.

The complete surviving-or-boundary port partition proves total redirection
naturality. The surviving branch uses actual port-edge transport; the
consumed branch keeps both exact endpoint roles and their selected ports.
All FIVE implemented carriers and all SIX stored raw incidence maps are
assembled into RawIncidenceIso, crossing the independent identity bridges.
No actual entity or incidence is recovered from a count.

Inputs are actual piecewise MoleculeDataIso maps and the forward adjacent
interface square, not a desired target glued-molecule isomorphism.
No extra label law, kernel, forest, or root-family equality is required.
Complete layer and initial-link endpoint compatibility are separate; this
module does not claim general source-class descent or full (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
  MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
variable (hcompatible : Equation588PiecewiseInterfaceCompatible source target pieceIso)

theorem equation588GlobalPortEdge_map_of_pieceIso
    (port : Equation588TaggedPort source) :
    equation588GlobalPortEdge
        (equation588TaggedPortEquivOfPieceIso source target pieceIso port) =
      equation588GlobalEdgeSlotEquivOfPieceIso source target pieceIso hcompatible
        (equation588GlobalPortEdge port) := by
  obtain ⟨partition, rfl⟩ :=
    (equation588TaggedPortEquivSurvivingOrBoundary
      source).symm.surjective port
  rcases partition with surviving | boundary
  · change equation588GlobalPortEdge
        (equation588TaggedPortEquivOfPieceIso source target pieceIso surviving.1) =
      equation588GlobalEdgeSlotEquivOfPieceIso source target pieceIso hcompatible
        (equation588GlobalPortEdge surviving.1)
    have oldSurvives : Equation588TaggedEdgeSurvives
        (equation588TaggedPortEdge target
          (equation588TaggedPortEquivOfPieceIso source target pieceIso surviving.1)) := by
      rw [equation588TaggedPortEquivOfPieceIso_edge]
      exact (equation588TaggedEdge_survives_iff_of_pieceIso
        source target pieceIso hcompatible _).mpr surviving.2
    rw [equation588GlobalPortEdge_of_survives _ oldSurvives,
      equation588GlobalPortEdge_of_survives _ surviving.2]
    apply congrArg Sum.inl
    exact Subtype.ext
      (equation588TaggedPortEquivOfPieceIso_edge source target pieceIso surviving.1)
  · change equation588GlobalPortEdge
        (equation588TaggedPortEquivOfPieceIso source target pieceIso
          (equation588GlobalCompressionBoundaryPort boundary)) =
      equation588GlobalEdgeSlotEquivOfPieceIso source target pieceIso hcompatible
        (equation588GlobalPortEdge (equation588GlobalCompressionBoundaryPort boundary))
    rw [equation588GlobalCompressionBoundaryPortOfPieceIso source target pieceIso hcompatible
      boundary.1 boundary.2, equation588GlobalPortEdge_boundaryPort,
      equation588GlobalPortEdge_boundaryPort]
    rfl

theorem equation588CandidateRawPortEquivOfPieceIso_edge
    (port : (equation588CandidateRawIncidence
      source).Port) :
    (equation588CandidateRawIncidence target).portEdge
        (equation588CandidateRawPortEquivOfPieceIso source target pieceIso port) =
      equation588CandidateRawEdgeEquivOfPieceIso source target pieceIso hcompatible
        ((equation588CandidateRawIncidence
          source).portEdge port) := by
  obtain ⟨tagged, rfl⟩ :=
    (equation588TaggedPortEquivIdentity
      source).surjective port
  rw [equation588CandidateRawPortEquivOfPieceIso_identity,
    equation588CandidateRawIncidence_portEdge_naming,
    equation588CandidateRawIncidence_portEdge_naming,
    equation588CandidateRawEdgeEquivOfPieceIso_identity]
  exact congrArg (equation588GlobalEdgeSlotEquivIdentity target)
    (equation588GlobalPortEdge_map_of_pieceIso source target pieceIso hcompatible tagged)

def equation588CandidateRawIncidenceIsoOfPieceIso :
    RawIncidenceIso
      (equation588CandidateRawIncidence source)
      (equation588CandidateRawIncidence target) where
  atomEquiv := equation588CandidateRawAtomEquivOfPieceIso source target pieceIso
  edgeEquiv := equation588CandidateRawEdgeEquivOfPieceIso source target pieceIso hcompatible
  portEquiv := equation588CandidateRawPortEquivOfPieceIso source target pieceIso
  lineEquiv := equation588CandidateRawLineEquivOfPieceIso source target pieceIso hcompatible
  linkEquiv := equation588CandidateRawLinkEquivOfPieceIso source target pieceIso
  atomKind_map := equation588CandidateRawAtomEquivOfPieceIso_kind source target pieceIso
  edgeForm_map := equation588CandidateRawEdgeEquivOfPieceIso_edgeForm source target pieceIso hcompatible
  portEdge_map := equation588CandidateRawPortEquivOfPieceIso_edge source target pieceIso hcompatible
  portAtom_map := equation588CandidateRawPortEquivOfPieceIso_atom source target pieceIso
  portSide_map := equation588CandidateRawPortEquivOfPieceIso_side source target pieceIso
  lineOfEdge_map := equation588CandidateRawEdgeEquivOfPieceIso_lineOfEdge source target pieceIso hcompatible

end

end Boltzmann.HardSphere
