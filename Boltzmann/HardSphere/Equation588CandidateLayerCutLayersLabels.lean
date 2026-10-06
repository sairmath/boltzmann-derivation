module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutAtomPorts
public import Boltzmann.HardSphere.Equation588CandidateCrossingRootEquiv
public import Boltzmann.Molecule.LayerCutLabeledMolecule

/-!
The actual selected cut of an arbitrary candidate retains the source piece's
complete stored physical bounds and lifespans. The root constructor is
recovered by the actual candidate crossing/source-root theorem, not by
identifying a physical endpoint with the root sentinel. With the explicit
inherited-label kernel, every literal source-piece label is also retained.

Source: Definitions 3.1--3.3, printed pages 25--27; Definitions 3.18--3.20,
pages 31--32; Definition 5.7 and its complete context, pages 38--43; and the
merge (5.87)--(5.88), pages 57--58 of the locked paper. None of these fields
assumes source fullness. In particular the ordinary submolecule rule in
Definition 8.1(3), pages 67--68, turns new crossing-bond boundaries into free
ends. If a consumed original endpoint was fixed, its status is not restored
by that cut. These stored-layer and label laws neither assume away that
separate form boundary nor assert a complete cut isomorphism.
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

/-- The complete stored physical bounds agree, not merely their lengths. -/
theorem equation588CandidateLayerCut_bounds :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).layers.bounds =
        (sequence.pieces piece).1.data.layers.bounds := by
  have single := equation588Piece_singleLayerAt sequence piece
  cases boundsEq : (sequence.pieces piece).1.data.layers.bounds with
  | mk lower upper interval =>
      have lowerEq : lower = piece.1 := by simpa only [boundsEq] using single.1
      have upperEq : upper = piece.1 := by simpa only [boundsEq] using single.2
      subst lower
      subst upper
      rfl

/-- Every actual atom retains the selected piece's exact physical layer. -/
theorem equation588CandidateLayerCut_atomLayer
    (atom : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Atom) :
    ((sequence.pieces piece).1.data.layers.atomLayer
        (equation588CandidateLayerCutAtomEquiv sequence piece atom)).1 =
      (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).layers.atomLayer atom).1 := by
  rcases equation588Piece_singleLayerAt sequence piece with ⟨lowest, highest⟩
  have lower := AtomLayer.lower_le ((sequence.pieces piece).1.data.layers.atomLayer
    (equation588CandidateLayerCutAtomEquiv sequence piece atom))
  have upper := AtomLayer.le_upper ((sequence.pieces piece).1.data.layers.atomLayer
    (equation588CandidateLayerCutAtomEquiv sequence piece atom))
  change _ = piece.1
  omega

/-- Every actual local line retains its source's stored start layer. -/
theorem equation588CandidateLayerCut_startLayer
    (line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line) :
    ((sequence.pieces piece).1.data.layers.startLayer
        (equation588CandidateLayerCutLineEquiv sequence piece line)).1 =
      (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).layers.startLayer line).1 := by
  rcases equation588Piece_singleLayerAt sequence piece with ⟨lowest, highest⟩
  have lower := AtomLayer.lower_le ((sequence.pieces piece).1.data.layers.startLayer
    (equation588CandidateLayerCutLineEquiv sequence piece line))
  have upper := AtomLayer.le_upper ((sequence.pieces piece).1.data.layers.startLayer
    (equation588CandidateLayerCutLineEquiv sequence piece line))
  change _ = piece.1
  omega

/-- The local root predicate is exactly the source piece's root predicate. -/
theorem equation588CandidateLayerCut_isRootLine_iff
    (line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line) :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).layers.IsRootLine line ↔
        (sequence.pieces piece).1.data.layers.IsRootLine
          (equation588CandidateLayerCutLineEquiv sequence piece line) := by
  obtain ⟨sourceLine, rfl⟩ :=
    (equation588CandidateLayerCutLineEquiv sequence piece).symm.surjective line
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutLineEquiv_symm]
  change ((equation588CandidateMoleculeData sequence).layerCutLayerData
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer piece)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer piece))).IsRootLine _ ↔ _
  rw [MoleculeData.layerCutLayerData_isRootLine_naming_iff]
  exact equation588PieceLineToCandidateRaw_crosses_iff_isRoot sequence piece sourceLine

/-- The full finish constructor and physical index are preserved. Together
with the proved bounds equality this is exact stored finish preservation. -/
theorem equation588CandidateLayerCut_finishLayer
    (line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line) :
    FinishLayer.exactCode ((sequence.pieces piece).1.data.layers.finishLayer
        (equation588CandidateLayerCutLineEquiv sequence piece line)) =
      FinishLayer.exactCode
        (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).layers.finishLayer line) := by
  obtain ⟨sourceLine, rfl⟩ :=
    (equation588CandidateLayerCutLineEquiv sequence piece).symm.surjective line
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutLineEquiv_symm]
  change _ = FinishLayer.exactCode
    (((equation588CandidateMoleculeData sequence).layerCutLayerData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)
      ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
        (equation588CandidatePieceLayer piece))).finishLayer _)
  rw [MoleculeData.layerCutLayerData_finishLayer_naming]
  change _ = FinishLayer.exactCode
    (if (equation588CandidateLayerData sequence).LineCrossesAt
        (equation588PieceLineToCandidateRaw sequence piece sourceLine)
        (equation588CandidatePieceLayer piece) then FinishLayer.rootSentinel
      else FinishLayer.physical _)
  cases sourceFinish : (sequence.pieces piece).1.data.layers.finishLayer sourceLine with
  | physical last =>
      have notCrossing : ¬ (equation588CandidateLayerData sequence).LineCrossesAt
          (equation588PieceLineToCandidateRaw sequence piece sourceLine)
          (equation588CandidatePieceLayer piece) := by
        intro crossing
        have root := (equation588PieceLineToCandidateRaw_crosses_iff_isRoot
          sequence piece sourceLine).mp crossing
        change (sequence.pieces piece).1.data.layers.finishLayer sourceLine = .rootSentinel at root
        rw [sourceFinish] at root
        cases root
      rw [ite_eq_right notCrossing]
      change some last.1 = some piece.1
      rcases equation588Piece_singleLayerAt sequence piece with ⟨lowest, highest⟩
      have lower := AtomLayer.lower_le last
      have upper := AtomLayer.le_upper last
      congr 1
      omega
  | rootSentinel =>
      have crossing := (equation588PieceLineToCandidateRaw_crosses_iff_isRoot
        sequence piece sourceLine).mpr sourceFinish
      rw [ite_eq_left crossing]
      rfl

/-- Under its EXPLICIT inherited-label kernel, the actual labeled cut
retains every literal source-piece label, including non-root labels. -/
theorem equation588CandidateLayerCut_label
    (hkernel : Equation588InheritedLabelKernelExact sequence)
    (line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line) :
    (sequence.pieces piece).1.labels
        (equation588CandidateLayerCutLineEquiv sequence piece line) =
      ((equation588CandidateLabeledMolecule sequence hkernel).layerCut
        (equation588CandidatePieceLayer piece)).labels line := by
  obtain ⟨sourceLine, rfl⟩ :=
    (equation588CandidateLayerCutLineEquiv sequence piece).symm.surjective line
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutLineEquiv_symm]
  erw [LabeledMolecule.layerCut_labels_naming]
  change (sequence.pieces piece).1.labels sourceLine =
    equation588CandidateLineLabeling sequence hkernel
      (equation588PushoutLineEquivIdentity sequence
        (equation588PushoutLineMk sequence ⟨piece, sourceLine⟩))
  rw [equation588CandidateLineLabeling_mk]
  rfl

end

end Boltzmann.HardSphere
