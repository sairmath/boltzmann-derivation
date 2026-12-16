module

public import Boltzmann.HardSphere.Equation588PiecewiseRawIncidenceIso
public import Boltzmann.HardSphere.Equation588PiecewiseInitialLinkLines
public import Boltzmann.HardSphere.Equation588PiecewiseLineLayers

/-!
# Full candidate molecule-data naturality under compatible piecewise maps

Source: COMPLETE molecule structure in Definition 3.1 and the line/end
bijection in Definition 3.6(1), printed pages 25--27; adjacent merging
before (5.88), pages 57--58 with Figure 11, of the locked v3 paper.

The five-carrier raw incidence isomorphism, exact bounds and atom layers,
complete start and finish layers (including the separate root sentinel),
and EVERY complete unordered initial-link endpoint pair construct an actual
MoleculeDataIso. Initial bottom-end pairs are recovered through the proved
symmetric-square endpoint/line equivalence. No stored field is omitted or
supplied as an assumed target isomorphism.

The only inputs are the displayed source/target exact sequences, actual
piecewise MoleculeDataIso maps, and the forward adjacent-interface square.
No label law, kernel, forest, or root-family equality is required.
Labeled candidate compatibility is separate. This is full DATA naturality
under the stated inputs, not arbitrary coarse source-class descent, reverse
coverage, enumeration, or the complete (5.88) quotient/sum/integral identity.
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
variable (compatible : Equation588PiecewiseInterfaceCompatible source target pieceIso)

/-- The actual compatible piecewise maps induce an isomorphism of every
stored candidate molecule field, not only its line carrier or counts. -/
def equation588CandidateMoleculeDataIsoOfPieceIso :
    MoleculeDataIso (equation588CandidateMoleculeData source)
      (equation588CandidateMoleculeData target) where
  incidenceIso := equation588CandidateRawIncidenceIsoOfPieceIso
    source target pieceIso compatible
  bounds_eq := rfl
  atomLayer_map atom := congrArg Subtype.val
    (equation588CandidateRawAtomEquivOfPieceIso_layer source target pieceIso atom)
  startLayer_map line := congrArg Subtype.val
    (equation588Candidate_startLayer_of_pieceIso source target pieceIso compatible line).symm
  finishLayer_map line :=
    (equation588Candidate_finishLayer_exactCode_of_pieceIso
      source target pieceIso compatible line).symm
  linkEnds_map link :=
    (RawIncidenceIso.linkEnds_map_iff_linkLines_map
      (equation588CandidateRawIncidenceIsoOfPieceIso
        source target pieceIso compatible)
      (equation588CandidateMoleculeData source).links
      (equation588CandidateMoleculeData target).links
      (equation588CandidateMoleculeData_wellFormed source).lineEndWellFormed
      (equation588CandidateMoleculeData_wellFormed target).lineEndWellFormed link).mpr
        (equation588Candidate_linkLines_map_of_pieceIso
          source target pieceIso compatible link)

/-- The bundled molecule-data map retains the independently proved actual
raw incidence isomorphism exactly. -/
@[simp] theorem equation588CandidateMoleculeDataIsoOfPieceIso_incidenceIso :
    (equation588CandidateMoleculeDataIsoOfPieceIso
      source target pieceIso compatible).incidenceIso =
      equation588CandidateRawIncidenceIsoOfPieceIso
        source target pieceIso compatible := rfl

end

end Boltzmann.HardSphere
