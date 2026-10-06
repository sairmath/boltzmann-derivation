module

public import Boltzmann.HardSphere.LayerCutPregluingData
public import Boltzmann.HardSphere.LayerCutPushoutRecovery
public import Boltzmann.HardSphere.Equation588CandidateInitialLinkGraphEquiv
public import Boltzmann.Molecule.LayerCutInitialLinkGraph

/-!
# Actual candidate links and their complete original line endpoint pairs

The first actual cut is transported to the original bottom cut, whose
complete link equivalence retains every original link identity. Composing
with the full candidate-to-first-piece link equivalence recovers all
original links. Separately, the actual candidate raw line names are decoded
through both the Identity and original occurrence-quotient equivalences.
The entire unordered initial-link LINE pair commutes with these exact maps,
including diagonals and shared endpoint lines. No link-end square, edge
recovery, full raw isomorphism or equality of quotient classes is asserted.

Source: Definition 3.1(3), printed pages 25--27; the bottom boundary in
Definition 3.20, pages 31--32; and (5.87)--(5.88), pages 57--58.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private def cutLinkAtBottomEquiv (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (bottom : layer = M.data.layers.bounds.bottom) :
    (M.layerCut layer).data.incidence.Link ≃ M.data.incidence.Link := by
  subst layer
  exact (M.data.layerCutBottomLinkEquiv M.wellFormed).symm

private theorem cutLinkAtBottomEquiv_value (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (bottom : layer = M.data.layers.bounds.bottom)
    (link : (M.layerCut layer).data.incidence.Link) :
    cutLinkAtBottomEquiv M layer bottom link =
      ((M.data.layerCutInitialLinkEquivIdentity layer).symm link).1 := by
  subst layer
  rfl

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- The complete actual first-piece link carrier recovers every original
link through the proved bottom-cut equivalence, with no zero-link premise. -/
def layerCutFirstPieceLinkEquivOriginal :
    ((layerCutExactRegularSequence parameters ell M representative).pieces
      (equation588FirstPositiveLayer ell)).1.data.incidence.Link ≃ M.data.incidence.Link :=
  cutLinkAtBottomEquiv M
    (layerCutSourcePhysicalLayer parameters ell M representative (equation588FirstPositiveLayer ell))
    (layerCutSourcePhysicalLayer_first parameters ell M representative)

/-- Recovering the first-piece link is exactly its fixed original raw
link decoder; transporting the physical layer changes no link identity. -/
@[simp] theorem layerCutFirstPieceLinkEquivOriginal_value
    (link : ((layerCutExactRegularSequence parameters ell M representative).pieces
      (equation588FirstPositiveLayer ell)).1.data.incidence.Link) :
    layerCutFirstPieceLinkEquivOriginal parameters ell M representative link =
      ((M.data.layerCutInitialLinkEquivIdentity
        (layerCutSourcePhysicalLayer parameters ell M representative
          (equation588FirstPositiveLayer ell))).symm link).1 :=
  cutLinkAtBottomEquiv_value M _ _ link

/-- The complete actual candidate raw line carrier recovers the full
original raw line carrier through both explicit implementation bridges. -/
def layerCutCandidateRawLineEquiv :
    (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Line ≃ M.data.incidence.Line :=
  (equation588PushoutLineEquivIdentity
    (layerCutExactRegularSequence parameters ell M representative)).symm.trans
      (layerCutPushoutLineEquivOriginalLine parameters ell M representative)

/-- Every actual named tagged line recovers its precise original raw owner. -/
@[simp] theorem layerCutCandidateRawLineEquiv_identity
    (line : Equation588TaggedLine (layerCutExactRegularSequence parameters ell M representative)) :
    layerCutCandidateRawLineEquiv parameters ell M representative
      (equation588PushoutLineEquivIdentity
        (layerCutExactRegularSequence parameters ell M representative)
        (equation588PushoutLineMk
          (layerCutExactRegularSequence parameters ell M representative) line)) =
      (layerCutTaggedLineEquivOccurrence parameters ell M representative line).2.1 := by
  change layerCutPushoutLineEquivOriginalLine parameters ell M representative
    ((equation588PushoutLineEquivIdentity _).symm (equation588PushoutLineEquivIdentity _ _)) = _
  rw [Equiv.symm_apply_apply, layerCutPushoutLineEquivOriginalLine_mk]

/-- In particular, every actual first-piece line recovers its exact bottom
occurring-line decoder, including lines incident to no atoms. -/
@[simp] theorem layerCutCandidateRawLineEquiv_firstPiece
    (line : ((layerCutExactRegularSequence parameters ell M representative).pieces
      (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    layerCutCandidateRawLineEquiv parameters ell M representative
      (equation588FirstPieceLineToCandidateRaw
        (layerCutExactRegularSequence parameters ell M representative) line) =
      ((M.data.layerCutLineEquivIdentity
        (layerCutSourcePhysicalLayer parameters ell M representative
          (equation588FirstPositiveLayer ell))).symm line).1 :=
  layerCutCandidateRawLineEquiv_identity parameters ell M representative
    ⟨equation588FirstPositiveLayer ell, line⟩

/-- All actual candidate link identities recover all original link identities.
Neither support nor adjacency is used to replace the complete link carrier. -/
def layerCutCandidateRawLinkEquiv :
    (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Link ≃ M.data.incidence.Link :=
  (equation588CandidateRawLinkEquivFirstPieceLink
    (layerCutExactRegularSequence parameters ell M representative)).trans
      (layerCutFirstPieceLinkEquivOriginal parameters ell M representative)

/-- Link recovery is the literal original decoder of its exact first-piece
identity, after decoding the actual candidate implementation. -/
@[simp] theorem layerCutCandidateRawLinkEquiv_value
    (link : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Link) :
    layerCutCandidateRawLinkEquiv parameters ell M representative link =
      ((M.data.layerCutInitialLinkEquivIdentity
        (layerCutSourcePhysicalLayer parameters ell M representative
          (equation588FirstPositiveLayer ell))).symm
        (equation588CandidateRawLinkEquivFirstPieceLink
          (layerCutExactRegularSequence parameters ell M representative) link)).1 :=
  layerCutFirstPieceLinkEquivOriginal_value parameters ell M representative _

/-- The entire unordered candidate initial-link LINE pair is the original
pair of the recovered actual link. This does not assert a link-END square. -/
theorem layerCutCandidate_linkLines
    (link : (equation588CandidateRawIncidence
      (layerCutExactRegularSequence parameters ell M representative)).Link) :
    Sym2.map (layerCutCandidateRawLineEquiv parameters ell M representative)
      ((equation588CandidateMoleculeData
        (layerCutExactRegularSequence parameters ell M representative)).links.linkLines
        (equation588CandidateMoleculeData_wellFormed
          (layerCutExactRegularSequence parameters ell M representative)).lineEndWellFormed link) =
      M.data.links.linkLines M.wellFormed.lineEndWellFormed
        (layerCutCandidateRawLinkEquiv parameters ell M representative link) := by
  rw [equation588Candidate_linkLines, Sym2.map_map]
  have mapEq :
      (layerCutCandidateRawLineEquiv parameters ell M representative ∘
        equation588FirstPieceLineToCandidateRaw
          (layerCutExactRegularSequence parameters ell M representative)) =
      fun line => ((M.data.layerCutLineEquivIdentity
        (layerCutSourcePhysicalLayer parameters ell M representative
          (equation588FirstPositiveLayer ell))).symm line).1 := by
    funext line
    exact layerCutCandidateRawLineEquiv_firstPiece parameters ell M representative line
  rw [mapEq, layerCutCandidateRawLinkEquiv_value]
  let firstLink := equation588CandidateRawLinkEquivFirstPieceLink
    (layerCutExactRegularSequence parameters ell M representative) link
  let physical := layerCutSourcePhysicalLayer parameters ell M representative
    (equation588FirstPositiveLayer ell)
  obtain ⟨original, originalName⟩ := (M.data.layerCutInitialLinkEquivIdentity physical).surjective firstLink
  change Sym2.map (fun line => ((M.data.layerCutLineEquivIdentity physical).symm line).1)
      ((M.data.layerCutInitialLinkData M.wellFormed physical).linkLines
        (M.data.layerCutRawIncidence_lineEndWellFormed M.wellFormed physical
          (M.data.layerCutInitialLinkCount physical)) firstLink) =
    M.data.links.linkLines M.wellFormed.lineEndWellFormed
      ((M.data.layerCutInitialLinkEquivIdentity physical).symm firstLink).1
  rw [← originalName, Equiv.symm_apply_apply]
  exact M.data.layerCutInitialLinkData_linkLines_forget M.wellFormed physical original

end

end Boltzmann.HardSphere
