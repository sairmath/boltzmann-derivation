module

public import Boltzmann.HardSphere.Equation588PiecewiseRawCarriers
public import Boltzmann.HardSphere.Equation588PiecewiseRawLineEquiv
public import Boltzmann.HardSphere.Equation588CandidateInitialLinkGraphEquiv
public import Boltzmann.Molecule.InitialLinkEndpointIsomorphism

/-!
# Complete candidate initial-link pairs under compatible actual piece maps

Source: Definition 3.1(3)'s complete initial-link bottom-end pairs and
Definition 3.6(1)'s line/end bijection, printed pages 26--27; the source-piece
merge before (5.88), pages 57--58, of the locked v3 paper.

The forced first-piece tag, both actual raw link identity bridges, and
the genuine first-piece link equivalence commute. Exact fixed-piece line
projection transports EVERY unordered pair, including diagonals and
shared endpoints. The first piece's stored endpoint law supplies the full
candidate line-pair law through the explicit bottom-end/line-pair bridge.
No forest support, label set, or selected endpoint ordering replaces a pair.

The first two link-carrier laws require only actual piecewise data maps.
The line-projection and complete candidate-pair laws additionally require
the displayed forward interface square. No label law, kernel, forest, H0
equality, or target candidate isomorphism is assumed. Full molecule and
source-class conclusions are separate.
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

/-- Forgetting the forced first-piece tag commutes with the actual
piecewise link equivalence, including its dependent carrier transport. -/
theorem equation588TaggedLinkEquivFirstPieceLink_map_of_pieceIso
    (link : Equation588TaggedLink source) :
    equation588TaggedLinkEquivFirstPieceLink target
        (equation588TaggedLinkEquivOfPieceIso source target pieceIso link) =
      (pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.linkEquiv
        (equation588TaggedLinkEquivFirstPieceLink source link) := by
  rcases link with ⟨piece, localLink⟩
  have pieceEq : piece = equation588FirstPositiveLayer ell :=
    equation588TaggedLink_piece_eq_first (sequence := source) ⟨piece, localLink⟩
  subst piece
  rw [equation588TaggedLinkEquivOfPieceIso_mk]
  rfl

/-- The exact implemented link map commutes with both first-piece
decodings. No comparison of finite link counts is substituted for the map. -/
theorem equation588CandidateRawLinkEquivOfPieceIso_firstPieceLink
    (link : (equation588CandidateRawIncidence source).Link) :
    equation588CandidateRawLinkEquivFirstPieceLink target
        (equation588CandidateRawLinkEquivOfPieceIso source target pieceIso link) =
      (pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.linkEquiv
        (equation588CandidateRawLinkEquivFirstPieceLink source link) := by
  obtain ⟨tagged, rfl⟩ := (equation588TaggedLinkEquivIdentity source).surjective link
  rw [equation588CandidateRawLinkEquivOfPieceIso_identity]
  change equation588TaggedLinkEquivFirstPieceLink target
      ((equation588TaggedLinkEquivIdentity target).symm
        (equation588TaggedLinkEquivIdentity target
          (equation588TaggedLinkEquivOfPieceIso source target pieceIso tagged))) =
    (pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.linkEquiv
      (equation588TaggedLinkEquivFirstPieceLink source
        ((equation588TaggedLinkEquivIdentity source).symm
          (equation588TaggedLinkEquivIdentity source tagged)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact equation588TaggedLinkEquivFirstPieceLink_map_of_pieceIso
    source target pieceIso tagged

variable (compatible : Equation588PiecewiseInterfaceCompatible source target pieceIso)

/-- The first-piece line encoding is transported through the actual
committed raw-line equivalence and the actual first-piece line map. -/
theorem equation588CandidateRawLineEquivOfPieceIso_firstPieceLine
    (line : (source.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    equation588CandidateRawLineEquivOfPieceIso source target pieceIso compatible
        (equation588FirstPieceLineToCandidateRaw source line) =
      equation588FirstPieceLineToCandidateRaw target
        ((pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.lineEquiv line) :=
  equation588CandidateRawLineEquivOfPieceIso_pieceLine source target pieceIso compatible
    (equation588FirstPositiveLayer ell) line

/-- Every full unordered pair of lines in a fixed source piece commutes
with projection to candidate lines. Diagonal pairs are included. -/
theorem equation588CandidateRawLineEquivOfPieceIso_pieceLinePair
    (piece : PositiveCumulantLayerIndex ell.1)
    (pair : Sym2 (source.pieces piece).1.data.incidence.Line) :
    Sym2.map (equation588CandidateRawLineEquivOfPieceIso source target pieceIso compatible)
        (Sym2.map (equation588PieceLineToCandidateRaw source piece) pair) =
      Sym2.map (equation588PieceLineToCandidateRaw target piece)
        (Sym2.map (pieceIso piece).incidenceIso.lineEquiv pair) := by
  rw [Sym2.map_map, Sym2.map_map]
  apply Sym2.map_congr
  intro line _incident
  exact equation588CandidateRawLineEquivOfPieceIso_pieceLine
    source target pieceIso compatible piece line

/-- Each complete candidate initial-link line pair commutes with the
actual link and line equivalences. The proof uses the first piece's stored
endpoint law, not forest support or a selected endpoint ordering. -/
theorem equation588Candidate_linkLines_map_of_pieceIso
    (link : (equation588CandidateRawIncidence source).Link) :
    (equation588CandidateMoleculeData target).links.linkLines
        (equation588CandidateMoleculeData_wellFormed target).lineEndWellFormed
        (equation588CandidateRawLinkEquivOfPieceIso source target pieceIso link) =
      Sym2.map (equation588CandidateRawLineEquivOfPieceIso source target pieceIso compatible)
        ((equation588CandidateMoleculeData source).links.linkLines
          (equation588CandidateMoleculeData_wellFormed source).lineEndWellFormed link) := by
  let first := equation588FirstPositiveLayer ell
  have firstPair :
      (target.pieces first).1.data.links.linkLines
          (target.pieces first).1.wellFormed.lineEndWellFormed
          ((pieceIso first).incidenceIso.linkEquiv
            (equation588CandidateRawLinkEquivFirstPieceLink source link)) =
        Sym2.map (pieceIso first).incidenceIso.lineEquiv
          ((source.pieces first).1.data.links.linkLines
            (source.pieces first).1.wellFormed.lineEndWellFormed
            (equation588CandidateRawLinkEquivFirstPieceLink source link)) :=
    ((pieceIso first).incidenceIso.linkEnds_map_iff_linkLines_map
      (source.pieces first).1.data.links (target.pieces first).1.data.links
      (source.pieces first).1.wellFormed.lineEndWellFormed
      (target.pieces first).1.wellFormed.lineEndWellFormed
      (equation588CandidateRawLinkEquivFirstPieceLink source link)).mp
        ((pieceIso first).linkEnds_map
          (equation588CandidateRawLinkEquivFirstPieceLink source link))
  rw [equation588Candidate_linkLines, equation588Candidate_linkLines,
    equation588CandidateRawLinkEquivOfPieceIso_firstPieceLink,
    firstPair]
  exact (equation588CandidateRawLineEquivOfPieceIso_pieceLinePair
    source target pieceIso compatible first _).symm

end

end Boltzmann.HardSphere
