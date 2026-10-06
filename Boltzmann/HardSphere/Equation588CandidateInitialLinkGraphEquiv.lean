module

public import Boltzmann.HardSphere.Equation588CandidateOccurringLineEquiv
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# Initial-link graph transport for the equation-(5.88) candidate

Source: Definition 3.1(3), printed page 26; Definition 3.20(1c)--(1d),
printed pages 31--32; and the initial-link convention after equation (5.88),
printed page 58, in the locked arXiv:2408.07818v3 paper.

The candidate initial links correspond exactly to the first source piece's
links.  Their literal unordered line-endpoint pairs are preserved.  Explicit
bottom-line and link-edge equivalences construct a multigraph isomorphism
and transport the forest predicate in both directions.  This theorem does
not provide a source forest certificate.  The independent line-incidence
iff supplies the bottom clause-(1d) transport.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Combinatorics

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

theorem equation588Candidate_linkLines
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (link : (equation588CandidateRawIncidence sequence).Link) :
    (equation588CandidateMoleculeData sequence).links.linkLines
        (equation588CandidateMoleculeData_wellFormed sequence).lineEndWellFormed
        link =
      Sym2.map (equation588FirstPieceLineToCandidateRaw sequence)
        ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.links.linkLines
          (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed.lineEndWellFormed
          (equation588CandidateRawLinkEquivFirstPieceLink sequence link)) := by
  unfold InitialLinkData.linkLines
  change (equation588CandidateMoleculeData_wellFormed sequence).lineEndWellFormed.bottomEndPairEquivLinePair
      (Sym2.map (equation588FirstPieceBottomEndToCandidateRaw sequence)
      ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.links.linkEnds
        (equation588CandidateRawLinkEquivFirstPieceLink sequence link))) = _
  generalize (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.links.linkEnds
    (equation588CandidateRawLinkEquivFirstPieceLink sequence link) = pair
  induction pair using Sym2.inductionOn with
  | _ first second =>
      change Sym2.mk
          ((equation588CandidateRawIncidence sequence).lineOfEdge
            (equation588FirstPieceBottomEndToCandidateRaw sequence first).1)
          ((equation588CandidateRawIncidence sequence).lineOfEdge
            (equation588FirstPieceBottomEndToCandidateRaw sequence second).1) =
        Sym2.mk
          (equation588FirstPieceLineToCandidateRaw sequence
            ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.lineOfEdge first.1))
          (equation588FirstPieceLineToCandidateRaw sequence
            ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.lineOfEdge second.1))
      rw [equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge,
        equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge]

theorem equation588Candidate_lineIncident_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (link : (equation588CandidateRawIncidence sequence).Link)
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    (equation588CandidateMoleculeData sequence).links.LineIncident
        (equation588CandidateMoleculeData_wellFormed sequence).lineEndWellFormed
        link (equation588FirstPieceLineToCandidateRaw sequence line) ↔
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.links.LineIncident
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed.lineEndWellFormed
        (equation588CandidateRawLinkEquivFirstPieceLink sequence link) line := by
  unfold InitialLinkData.LineIncident
  rw [equation588Candidate_linkLines]
  change equation588FirstPieceLineToCandidateRaw sequence line ∈
      Sym2.map (equation588FirstPieceLineToCandidateRaw sequence)
        ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.links.linkLines
          (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed.lineEndWellFormed
          (equation588CandidateRawLinkEquivFirstPieceLink sequence link)) ↔ _
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨source, hsource, equal⟩
    have sourceEqual := equation588FirstPieceLineToCandidateRaw_injective equal
    rwa [sourceEqual] at hsource
  · intro hline
    exact ⟨line, hline, rfl⟩

theorem equation588Candidate_lineHasInitialLink_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    (equation588CandidateMoleculeData sequence).LineHasInitialLink
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588FirstPieceLineToCandidateRaw sequence line) ↔
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.LineHasInitialLink
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed line := by
  constructor
  · rintro ⟨link, incident⟩
    exact ⟨equation588CandidateRawLinkEquivFirstPieceLink sequence link,
      (equation588Candidate_lineIncident_iff sequence link line).1 incident⟩
  · rintro ⟨link, incident⟩
    refine ⟨(equation588CandidateRawLinkEquivFirstPieceLink sequence).symm link,
      (equation588Candidate_lineIncident_iff sequence _ line).2 ?_⟩
    simpa using incident

theorem equation588FirstPiece_line_mem_bottom
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    line ∈ (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.layers.linesOccurringAt
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.layers.bounds.bottom := by
  have single := equation588Piece_singleLayerAt sequence (equation588FirstPositiveLayer ell)
  have bottomEqual :
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.layers.bounds.bottom =
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.layers.bounds.top := by
    apply Subtype.ext
    exact single.1.trans single.2.symm
  rw [bottomEqual]
  exact definition57320_line_mem_top single line

def equation588BottomLayerLineEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomLayerLine ≃
      (equation588CandidateMoleculeData sequence).BottomLayerLine where
  toFun line := equation588PieceLineEquivCandidateLinesOccurringAt sequence
    (equation588FirstPositiveLayer ell) line.1
  invFun line :=
    ⟨(equation588PieceLineEquivCandidateLinesOccurringAt sequence
      (equation588FirstPositiveLayer ell)).symm line,
      equation588FirstPiece_line_mem_bottom sequence _⟩
  left_inv line := by
    apply Subtype.ext
    exact (equation588PieceLineEquivCandidateLinesOccurringAt sequence
      (equation588FirstPositiveLayer ell)).left_inv line.1
  right_inv line := (equation588PieceLineEquivCandidateLinesOccurringAt sequence
    (equation588FirstPositiveLayer ell)).right_inv line

@[simp] theorem equation588BottomLayerLineEquiv_value
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomLayerLine) :
    (equation588BottomLayerLineEquiv sequence line).1 =
      equation588FirstPieceLineToCandidateRaw sequence line.1 := rfl

theorem equation588BottomInitialLinkJoins_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (link : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link)
    (first second : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomLayerLine) :
    (equation588CandidateMoleculeData sequence).BottomInitialLinkJoins
        (equation588CandidateMoleculeData_wellFormed sequence)
        ((equation588CandidateRawLinkEquivFirstPieceLink sequence).symm link)
        (equation588BottomLayerLineEquiv sequence first)
        (equation588BottomLayerLineEquiv sequence second) ↔
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkJoins
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed
        link first second := by
  unfold MoleculeData.BottomInitialLinkJoins
  rw [equation588Candidate_linkLines, Equiv.apply_symm_apply,
    equation588BottomLayerLineEquiv_value,
    equation588BottomLayerLineEquiv_value, ← Sym2.map_mk]
  exact (Sym2.map.injective equation588FirstPieceLineToCandidateRaw_injective).eq_iff

def equation588BottomInitialLinkEdgeEquiv
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkEdge
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed ≃
      (equation588CandidateMoleculeData sequence).BottomInitialLinkEdge
        (equation588CandidateMoleculeData_wellFormed sequence) :=
  Equiv.subtypeEquiv (equation588CandidateRawLinkEquivFirstPieceLink sequence).symm
    fun link => iff_of_true
      ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data
        |>.isBottomInitialLinkEdge_of_ellLo_eq_one
          (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed
          (equation588Piece_singleLayerAt sequence (equation588FirstPositiveLayer ell)).1 link)
      ((equation588CandidateMoleculeData sequence).isBottomInitialLinkEdge_of_ellLo_eq_one
        (equation588CandidateMoleculeData_wellFormed sequence) rfl _)

def equation588BottomInitialLinkMultigraphIso
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    FiniteUndirectedMultigraphIso
      ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.bottomInitialLinkMultigraph
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed)
      ((equation588CandidateMoleculeData sequence).bottomInitialLinkMultigraph
        (equation588CandidateMoleculeData_wellFormed sequence)) where
  vertexEquiv := equation588BottomLayerLineEquiv sequence
  edgeEquiv := equation588BottomInitialLinkEdgeEquiv sequence
  endpoints_map edge := by
    change (equation588CandidateMoleculeData sequence).bottomInitialLinkEndpoints
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588BottomInitialLinkEdgeEquiv sequence edge) =
      Sym2.map (equation588BottomLayerLineEquiv sequence)
        ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.bottomInitialLinkEndpoints
          (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed edge)
    generalize hp : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.bottomInitialLinkEndpoints
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed edge = pair
    induction pair using Sym2.inductionOn with
    | _ first second =>
        rw [Sym2.map_mk]
        apply ((equation588CandidateMoleculeData sequence).bottomInitialLinkEndpoints_eq_iff
          (equation588CandidateMoleculeData_wellFormed sequence) _ _ _).2
        apply (equation588BottomInitialLinkJoins_iff sequence edge.1 first second).2
        exact ((sequence.pieces (equation588FirstPositiveLayer ell)).1.data.bottomInitialLinkEndpoints_eq_iff
          (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed edge first second).1 hp

theorem equation588BottomInitialLinkGraphIsForest_iff
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
        (sequence.pieces (equation588FirstPositiveLayer ell)).1.wellFormed ↔
      (equation588CandidateMoleculeData sequence).BottomInitialLinkGraphIsForest
        (equation588CandidateMoleculeData_wellFormed sequence) :=
  (equation588BottomInitialLinkMultigraphIso sequence).isForest_iff

end

end Boltzmann.HardSphere
