module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutMarkedRawRecovery
public import Boltzmann.Molecule.Definition317EndDecoration
public import Boltzmann.Molecule.Definition317GeometricPrescriptionNaturality
public import Boltzmann.HardSphere.Definition322GeometricOperatorNaturality
public import Boltzmann.HardSphere.Definition322EndDecoration

/-!
# Geometric cut/source matching with the original end decorations

The cut-to-source carrier maps in (5.87)--(5.88) recover an isomorphism
AFTER both objects are freely retagged. No consumed-free condition is
needed. The complete link endpoints and layers are retained, not merely
the incidence graph. End-redecoration invariance then gives the actual
geometric governing equality for the ORIGINAL cut and source piece.
This does not assert that these original objects are isomorphic or in the
same Definition-3.3 class, and does not remove source-fiber multiplicities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation588GeometricCutRecovery
open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
  (piece : PositiveCumulantLayerIndex ell.1)

private abbrev cutData :=
  (equation588CandidateMoleculeData sequence).layerCutMoleculeData
    (equation588CandidateMoleculeData_wellFormed sequence) (equation588CandidatePieceLayer piece)

private theorem cutWellFormed : (cutData sequence piece).WellFormed :=
  (equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
    (equation588CandidateMoleculeData_wellFormed sequence) (equation588CandidatePieceLayer piece)

/-- Actual cut/source raw maps after freeing end decorations on BOTH sides.
Original fixed ends are not declared equal to the ordinary cut's free ends. -/
def freeRawIso : RawIncidenceIso (cutData sequence piece).definition73FreeEndRetag.incidence
    (sequence.pieces piece).1.data.definition73FreeEndRetag.incidence where
  atomEquiv := equation588CandidateLayerCutAtomEquiv sequence piece
  edgeEquiv := equation588CandidateLayerCutEdgeEquiv sequence piece
  portEquiv := equation588CandidateLayerCutPortEquiv sequence piece
  lineEquiv := equation588CandidateLayerCutLineEquiv sequence piece
  linkEquiv := equation588CandidateLayerCutLinkEquiv sequence piece
  atomKind_map := equation588CandidateLayerCutAtomEquiv_kind sequence piece
  edgeForm_map edge := by
    have recovered := equation588CandidateLayerCut_sourceEdgeForm_recovery sequence piece edge
    let retag : EdgeForm → EdgeForm := fun
      | .nonemptyEnd _ => .nonemptyEnd .free
      | form => form
    change retag ((sequence.pieces piece).1.data.incidence.edgeForm
      (equation588CandidateLayerCutEdgeEquiv sequence piece edge)) =
        retag ((cutData sequence piece).incidence.edgeForm edge)
    by_cases marked : edge ∈ equation588CandidateLayerCutConsumedFixedMarks sequence piece
    · exact (congrArg retag recovered).trans ((congrArg retag (ite_eq_left marked)).trans
        (congrArg retag (equation588CandidateLayerCut_consumedFixedMark_free sequence piece edge marked)).symm)
    · exact (congrArg retag recovered).trans (congrArg retag (ite_eq_right marked))
  portEdge_map port := (equation588CandidateLayerCutEdgeEquiv_portEdge sequence piece port).symm
  portAtom_map := equation588CandidateLayerCutPortEquiv_atom sequence piece
  portSide_map := equation588CandidateLayerCutPortEquiv_side sequence piece
  lineOfEdge_map := equation588CandidateLayerCutEdgeEquiv_owner sequence piece

/-- Complete retagged data recovery: physical bounds, atom layers, line
lifespans and the actual unordered bottom-end pair of every initial link. -/
def freeDataIso : MoleculeDataIso (cutData sequence piece).definition73FreeEndRetag
    (sequence.pieces piece).1.data.definition73FreeEndRetag where
  incidenceIso := freeRawIso sequence piece
  bounds_eq := equation588CandidateLayerCut_bounds sequence piece
  atomLayer_map := equation588CandidateLayerCut_atomLayer sequence piece
  startLayer_map := equation588CandidateLayerCut_startLayer sequence piece
  finishLayer_map := equation588CandidateLayerCut_finishLayer sequence piece
  linkEnds_map link := by
    apply (RawIncidenceIso.linkEnds_map_iff_linkLines_map (freeRawIso sequence piece)
      (cutData sequence piece).links.definition73FreeEndRetag
      (sequence.pieces piece).1.data.links.definition73FreeEndRetag
      (cutWellFormed sequence piece).definition73FreeEndRetag.lineEndWellFormed
      (sequence.pieces piece).1.wellFormed.definition73FreeEndRetag.lineEndWellFormed link).mpr
    exact ((sequence.pieces piece).1.data.links.definition73FreeEndRetag_linkLines
      (sequence.pieces piece).1.wellFormed.lineEndWellFormed
      (sequence.pieces piece).1.wellFormed.definition73FreeEndRetag.lineEndWellFormed
      (equation588CandidateLayerCutLinkEquiv sequence piece link)).trans
      ((equation588CandidateLayerCut_linkLines sequence piece link).trans
        (congrArg (Sym2.map (equation588CandidateLayerCutLineEquiv sequence piece))
          ((cutData sequence piece).links.definition73FreeEndRetag_linkLines
            (cutWellFormed sequence piece).lineEndWellFormed
            (cutWellFormed sequence piece).definition73FreeEndRetag.lineEndWellFormed link)).symm)

/-- The ORIGINAL source piece and ORIGINAL ordinary cut have the same
geometric governing decision under their actual carrier map, even with
consumed fixed ends. Every history and pair is covered, with canonical
physical charts proved compatible by the complete retagged isomorphism. -/
theorem geometricGoverning_cut_source {d : ℕ} {epsilon : ℝ} (tau terminal : ℝ≥0)
    (history : AdmissibleHistory d (cutData sequence piece).incidence.lineCount epsilon terminal)
    (pair : DistinctParticlePair (cutData sequence piece).incidence.lineCount) :
    definition317GeometricGoverning tau
        (MoleculeDataIso.canonicalNormalizedLineLabeling (cutData sequence piece)) terminal history pair =
      definition317GeometricGoverning tau
        (MoleculeDataIso.canonicalNormalizedLineLabeling (sequence.pieces piece).1.data) terminal
        (admissibleHistoryEquiv (freeDataIso sequence piece).lineFinEquiv epsilon terminal history)
        (distinctLabelPairCongr (freeDataIso sequence piece).lineFinEquiv pair) := by
  let iso := freeDataIso sequence piece
  have mapped := iso.definition317GeometricGoverning_iso (d := d) (epsilon := epsilon) tau
    (MoleculeDataIso.canonicalNormalizedLineLabeling (cutData sequence piece).definition73FreeEndRetag)
    (MoleculeDataIso.canonicalNormalizedLineLabeling (sequence.pieces piece).1.data.definition73FreeEndRetag)
    iso.normalizedLineLabelingCompatible_canonical terminal history pair
  have first := congrFun (congrFun (congrFun
    (Definition317EndDecoration.geometricGoverning_freeEndRetag (cutWellFormed sequence piece)
      (d := d) (epsilon := epsilon) tau
      (MoleculeDataIso.canonicalNormalizedLineLabeling (cutData sequence piece))) terminal) history) pair
  have second := congrFun (congrFun (congrFun
    (Definition317EndDecoration.geometricGoverning_freeEndRetag (sequence.pieces piece).1.wellFormed
      (d := d) (epsilon := epsilon) tau
      (MoleculeDataIso.canonicalNormalizedLineLabeling (sequence.pieces piece).1.data)) terminal)
      (admissibleHistoryEquiv iso.lineFinEquiv epsilon terminal history))
        (distinctLabelPairCongr iso.lineFinEquiv pair)
  exact first.symm.trans (mapped.trans second)

/-- Actual geometric C-source and ordinary-cut operators match under the
native particle chart even when their original classes differ. ONE output
conull set works for ALL real inputs. Source-input/forest identification is
still required before applying this to a sum over distinct source classes. -/
theorem ae_geometricUnsignedOperator_cut_source
    (isC : (sequence.pieces piece).1.data.IsCMolecule)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (sequence.pieces piece).1.data.incidence.lineCount ∂MeasureTheory.volume,
      ∀ density : Configuration d (cutData sequence piece).incidence.lineCount → ℝ,
        Definition322323GeometricDynamicsIntegral.geometricUnsignedOperator
          (allODeletedCMoleculeSelf (cutData sequence piece) (cutWellFormed sequence piece)
            ((freeDataIso sequence piece).isCMolecule_iff.mp isC))
          (MoleculeDataIso.canonicalNormalizedLineLabeling (cutData sequence piece))
          hd positive tau density ((freeDataIso sequence piece).configurationEquiv d output) =
        Definition322323GeometricDynamicsIntegral.geometricUnsignedOperator
          (allODeletedCMoleculeSelf (sequence.pieces piece).1.data (sequence.pieces piece).1.wellFormed isC)
          (MoleculeDataIso.canonicalNormalizedLineLabeling (sequence.pieces piece).1.data)
          hd positive tau (density ∘ (freeDataIso sequence piece).configurationEquiv d) output := by
  let iso := freeDataIso sequence piece
  have cutC : (cutData sequence piece).IsCMolecule := iso.isCMolecule_iff.mp isC
  have natural := Definition322GeometricOperatorNaturality.ae_geometricUnsignedOperator_iso iso
    (allODeletedCMoleculeSelf _ (cutWellFormed sequence piece).definition73FreeEndRetag cutC)
    (allODeletedCMoleculeSelf _ (sequence.pieces piece).1.wellFormed.definition73FreeEndRetag isC)
    (MoleculeDataIso.canonicalNormalizedLineLabeling (cutData sequence piece).definition73FreeEndRetag)
    (MoleculeDataIso.canonicalNormalizedLineLabeling (sequence.pieces piece).1.data.definition73FreeEndRetag)
    iso.normalizedLineLabelingCompatible_canonical hd positive tau
  filter_upwards [natural] with output good
  intro density
  exact (Definition322EndDecoration.unsignedOperator_freeEndRetag (cutWellFormed sequence piece) cutC
    (MoleculeDataIso.canonicalNormalizedLineLabeling (cutData sequence piece)) hd positive tau
    density (iso.configurationEquiv d output)).symm.trans
      ((good density).trans
        (Definition322EndDecoration.unsignedOperator_freeEndRetag (sequence.pieces piece).1.wellFormed isC
          (MoleculeDataIso.canonicalNormalizedLineLabeling (sequence.pieces piece).1.data)
          hd positive tau (density ∘ iso.configurationEquiv d) output))

end
end Boltzmann.HardSphere.Equation588GeometricCutRecovery
