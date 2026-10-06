module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutAtomPorts
public import Boltzmann.HardSphere.Equation588CandidateInitialLinkGraphEquiv
public import Boltzmann.Molecule.LayerCutInitialLinkEndpoints

/-!
# All initial links of an arbitrary candidate's actual selected cut

A source-piece link forces its actual piece to be layer one. Conversely,
every retained candidate link decodes to that same forced piece. Explicit
carrier maps retain every link identity, including the empty later-layer
carriers. The complete unordered line pair is handled separately; no form,
inherited label kernel, forest, or full cut isomorphism is assumed.

Source: Definition 3.1(3), page 26; Definition 5.7, pages 40--42;
the full construction (5.87)--(5.88), pages 57--58; and the ordinary
submolecule of Definition 8.1(3), pages 67--68 of the locked paper.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)

/-- All and only the selected piece's links give actual retained candidate
link identities. A real link itself supplies the required physical index. -/
def equation588PieceLinkEquivCandidateLayerLink :
    (sequence.pieces piece).1.data.incidence.Link ≃
      (equation588CandidateMoleculeData sequence).LayerCutInitialLink
        (equation588CandidatePieceLayer piece) :=
  Equiv.ofBijective
    (fun link => ⟨equation588TaggedLinkEquivIdentity sequence ⟨piece, link⟩, by
      have first := equation588TaggedLink_piece_eq_first
        (sequence := sequence) ⟨piece, link⟩
      exact congrArg Subtype.val first⟩)
    ⟨by
      intro first second equal
      have taggedEqual : (⟨piece, first⟩ : Equation588TaggedLink sequence) =
          ⟨piece, second⟩ :=
        (equation588TaggedLinkEquivIdentity sequence).injective
          (congrArg Subtype.val equal)
      have same : first = second := by
        exact Sigma.mk.inj_iff.mp taggedEqual |>.2 |> eq_of_heq
      exact same,
    by
      intro target
      let tagged := (equation588TaggedLinkEquivIdentity sequence).symm target.1
      have rawName : equation588TaggedLinkEquivIdentity sequence tagged = target.1 :=
        (equation588TaggedLinkEquivIdentity sequence).apply_symm_apply target.1
      have taggedFirst := equation588TaggedLink_piece_eq_first tagged
      have pieceFirst : piece = equation588FirstPositiveLayer ell :=
        Subtype.ext target.2
      rcases tagged with ⟨taggedPiece, taggedLink⟩
      have samePiece : taggedPiece = piece := taggedFirst.trans pieceFirst.symm
      subst taggedPiece
      exact ⟨taggedLink, Subtype.ext rawName⟩⟩

/-- The restricted link map retains its complete tagged raw identity. -/
@[simp] theorem equation588PieceLinkEquivCandidateLayerLink_val
    (link : (sequence.pieces piece).1.data.incidence.Link) :
    (equation588PieceLinkEquivCandidateLayerLink sequence piece link).1 =
      equation588TaggedLinkEquivIdentity sequence ⟨piece, link⟩ := rfl

/-- Complete actual cut links recover all selected source-piece links. -/
def equation588CandidateLayerCutLinkEquiv :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Link ≃
        (sequence.pieces piece).1.data.incidence.Link :=
  ((equation588CandidateMoleculeData sequence).layerCutInitialLinkEquivIdentity
    (equation588CandidatePieceLayer piece)).symm.trans
      (equation588PieceLinkEquivCandidateLayerLink sequence piece).symm

/-- The inverse link map preserves both exact finite identity namings. -/
@[simp] theorem equation588CandidateLayerCutLinkEquiv_symm
    (link : (sequence.pieces piece).1.data.incidence.Link) :
    (equation588CandidateLayerCutLinkEquiv sequence piece).symm link =
      (equation588CandidateMoleculeData sequence).layerCutInitialLinkEquivIdentity
        (equation588CandidatePieceLayer piece)
        (equation588PieceLinkEquivCandidateLayerLink sequence piece link) := rfl


/-- Decoding an actual cut line and then re-encoding its source piece
recovers the complete original candidate raw-line name. -/
theorem equation588CandidateLayerCutLineEquiv_encoded
    (line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line) :
    equation588PieceLineToCandidateRaw sequence piece
        (equation588CandidateLayerCutLineEquiv sequence piece line) =
      (((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
        (equation588CandidatePieceLayer piece)).symm line).1 := by
  obtain ⟨source, rfl⟩ :=
    (equation588CandidateLayerCutLineEquiv sequence piece).symm.surjective line
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutLineEquiv_symm,
    Equiv.symm_apply_apply]
  rfl

/-- Every actual cut initial-link identity has the exact source-piece
unordered LINE pair under the same complete Link and Line equivalences. -/
theorem equation588CandidateLayerCut_linkLines
    (link : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Link) :
    (sequence.pieces piece).1.data.links.linkLines
        (sequence.pieces piece).1.wellFormed.lineEndWellFormed
        (equation588CandidateLayerCutLinkEquiv sequence piece link) =
      Sym2.map (equation588CandidateLayerCutLineEquiv sequence piece)
        (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).links.linkLines
          ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
            (equation588CandidateMoleculeData_wellFormed sequence)
            (equation588CandidatePieceLayer piece)).lineEndWellFormed link) := by
  obtain ⟨source, rfl⟩ :=
    (equation588CandidateLayerCutLinkEquiv sequence piece).symm.surjective link
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutLinkEquiv_symm]
  have first := equation588TaggedLink_piece_eq_first
    (sequence := sequence) ⟨piece, source⟩
  change piece = equation588FirstPositiveLayer ell at first
  subst piece
  apply (Sym2.map.injective
    (equation588PieceLineToCandidateRaw_injective sequence
      (equation588FirstPositiveLayer ell)))
  rw [Sym2.map_map]
  have forgetting := (equation588CandidateMoleculeData sequence).layerCutInitialLinkData_linkLines_forget
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer (equation588FirstPositiveLayer ell))
    (equation588PieceLinkEquivCandidateLayerLink sequence
      (equation588FirstPositiveLayer ell) source)
  have global := equation588Candidate_linkLines sequence
    (equation588TaggedLinkEquivIdentity sequence
      ⟨equation588FirstPositiveLayer ell, source⟩)
  have decoded : equation588CandidateRawLinkEquivFirstPieceLink sequence
      (equation588TaggedLinkEquivIdentity sequence
        ⟨equation588FirstPositiveLayer ell, source⟩) = source := by
    change equation588TaggedLinkEquivFirstPieceLink sequence
      ((equation588TaggedLinkEquivIdentity sequence).symm
        (equation588TaggedLinkEquivIdentity sequence
          ⟨equation588FirstPositiveLayer ell, source⟩)) = source
    rw [Equiv.symm_apply_apply]
    rfl
  rw [decoded] at global
  have erase : (fun line => equation588PieceLineToCandidateRaw sequence
      (equation588FirstPositiveLayer ell)
      (equation588CandidateLayerCutLineEquiv sequence
        (equation588FirstPositiveLayer ell) line)) =
      (fun line => (((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
        (equation588CandidatePieceLayer (equation588FirstPositiveLayer ell))).symm line).1) :=
    funext (equation588CandidateLayerCutLineEquiv_encoded sequence
      (equation588FirstPositiveLayer ell))
  change Sym2.map (equation588PieceLineToCandidateRaw sequence
      (equation588FirstPositiveLayer ell)) _ =
    Sym2.map (fun line => equation588PieceLineToCandidateRaw sequence
      (equation588FirstPositiveLayer ell)
      (equation588CandidateLayerCutLineEquiv sequence
        (equation588FirstPositiveLayer ell) line)) _
  rw [erase]
  exact global.symm.trans forgetting.symm

end

end Boltzmann.HardSphere
