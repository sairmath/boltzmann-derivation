module

public import Boltzmann.HardSphere.Equation589PieceBirthDecomposition
public import Boltzmann.HardSphere.Equation588CandidateCrossingRootEquiv
public import Boltzmann.HardSphere.Equation588CandidateMoleculeData

/-!
# Original start-layer input factors in equation (5.91)

Source: second disjoint carrier identity (5.89) and input factors (5.91),
printed page 58, arXiv:2408.07818v3. The original piece-birth pushout
equivalence is transferred to the SAME native raw line carrier. Exact
start-layer readback is proved from native occurrence/crossing data and
the genuine adjacent interface, before reindexing the product of absolute
input density factors. This does not invoke any Penrose naturality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588

open Boltzmann.Molecule
open scoped BigOperators NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (data : Equation588ExactRegularPregluingData parameters ell H)

/-- The second carrier identity (5.89) lands in actual native raw lines. -/
def pieceBirthEquivCandidateLine :
    Equation589PieceBirthCarrier data ≃
      (equation588CandidateRawIncidence data.toEquation587ExactRegularRepresentativeSequence).Line :=
  (equation589PieceBirthCarrierEquivPushoutLine data).trans
    (equation588PushoutLineEquivIdentity data.toEquation587ExactRegularRepresentativeSequence)

/-- Every first-piece occurrence really starts at the original layer one. -/
theorem firstPiece_startLayer
    (line : (data.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    ((equation588CandidateLayerData data.toEquation587ExactRegularRepresentativeSequence).startLayer
      (equation588PieceLineToCandidateRaw data.toEquation587ExactRegularRepresentativeSequence
        (equation588FirstPositiveLayer ell) line)).1 = 1 := by
  have occurring := equation588PieceLineToCandidateRaw_lineOccursAt
    data.toEquation587ExactRegularRepresentativeSequence (equation588FirstPositiveLayer ell) line
  have lower := (Finset.mem_Icc.mp
    ((equation588CandidateLayerData data.toEquation587ExactRegularRepresentativeSequence).startLayer
      (equation588PieceLineToCandidateRaw data.toEquation587ExactRegularRepresentativeSequence
        (equation588FirstPositiveLayer ell) line)).2).1
  have upper : ((equation588CandidateLayerData
      data.toEquation587ExactRegularRepresentativeSequence).startLayer
        (equation588PieceLineToCandidateRaw data.toEquation587ExactRegularRepresentativeSequence
          (equation588FirstPositiveLayer ell) line)).1 ≤ 1 := occurring.1
  exact Nat.le_antisymm upper lower

/-- A piece line not descending from the previous displayed roots is born
at THIS piece, as a statement about the native candidate's actual start layer. -/
theorem retainedPiece_startLayer
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (data.pieces piece).1.data.incidence.Line)
    (notPrevious : (data.pieces piece).1.labels line ∉
      data.roots (equation587PreviousRootIndex piece)) :
    ((equation588CandidateLayerData data.toEquation587ExactRegularRepresentativeSequence).startLayer
      (equation588PieceLineToCandidateRaw data.toEquation587ExactRegularRepresentativeSequence
        piece line)).1 = piece.1 := by
  let sequence := data.toEquation587ExactRegularRepresentativeSequence
  let raw := equation588PieceLineToCandidateRaw sequence piece line
  let layers := equation588CandidateLayerData sequence
  have occurring := equation588PieceLineToCandidateRaw_lineOccursAt sequence piece line
  have startLe : (layers.startLayer raw).1 ≤ piece.1 := occurring.1
  apply Nat.le_antisymm startLe
  by_contra notLe
  have startLt : (layers.startLayer raw).1 < piece.1 := Nat.lt_of_not_ge notLe
  have lower : 1 ≤ (layers.startLayer raw).1 := (Finset.mem_Icc.mp (layers.startLayer raw).2).1
  have notFirst : piece.1 ≠ 1 := by omega
  let previous := equation589PieceBirthPreviousPositiveLayer piece notFirst
  have adjacent : previous.1 + 1 = piece.1 :=
    equation589PieceBirthPreviousPositiveLayer_succ piece notFirst
  have crossing : layers.LineCrossesAt raw (equation588CandidatePieceLayer previous) := by
    refine ⟨?_, ?_⟩
    · change (layers.startLayer raw).1 ≤ previous.1
      omega
    · cases finish : layers.finishLayer raw with
      | rootSentinel => trivial
      | physical finishLayer =>
          have endLe : piece.1 ≤ finishLayer.1 := by
            simpa only [layers, raw, finish, FinishLayer.Contains,
              equation588CandidatePieceLayer,
              Section15StructuralEngine.equation588CandidatePieceLayer] using occurring.2
          change previous.1 < finishLayer.1
          omega
  obtain ⟨root, rootName⟩ := (equation588RootLineEquivCandidateLinesCrossingAt sequence previous).surjective
    ⟨raw, (layers.mem_linesCrossingAt _ _).mpr crossing⟩
  have rootRaw : equation588PieceLineToCandidateRaw sequence previous root.1 = raw :=
    congrArg Subtype.val rootName
  have ownerStep : equation588PieceLineToCandidateRaw sequence previous root.1 =
      equation588PieceLineToCandidateRaw sequence piece
        (sequence.interfaceLineEquiv previous piece adjacent root).1 :=
    congrArg (equation588PushoutLineEquivIdentity sequence)
      (equation588PushoutLineMk_interface_eq sequence previous piece adjacent root)
  have lineSame : (sequence.interfaceLineEquiv previous piece adjacent root).1 = line :=
    equation588PieceLineToCandidateRaw_injective sequence piece (ownerStep.symm.trans rootRaw)
  have member : (data.pieces piece).1.labels
      (sequence.interfaceLineEquiv previous piece adjacent root).1 ∈
        data.roots (equation587CurrentRootIndex previous) :=
    ((data.pieces piece).1.labels.mem_linesLabeledBy _ _).mp
      (sequence.interfaceLineEquiv previous piece adjacent root).2
  apply notPrevious
  simpa only [lineSame, previous,
    equation589PieceBirthPreviousCurrentRootIndex_eq piece notFirst] using member

/-- Actual start-layer readback on the two DISJOINT birth branches. -/
theorem pieceBirth_startLayer (birth : Equation589PieceBirthCarrier data) :
    ((equation588CandidateLayerData data.toEquation587ExactRegularRepresentativeSequence).startLayer
      (pieceBirthEquivCandidateLine data birth)).1 =
      match birth with
      | .inl retained => retained.1.1
      | .inr _ => 1 := by
  cases birth with
  | inl retained =>
      exact retainedPiece_startLayer data retained.1 retained.2.1 retained.2.2
  | inr initial =>
      exact firstPiece_startLayer data (equation589InitialBoundaryLine data initial)

/-- The literal absolute density factors in (5.91), in the actual native
line coordinates. The factor at H0 uses time zero, not an arbitrary weight. -/
theorem inputDensity_product_eq
    (d : ℕ) (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (z : (equation588CandidateRawIncidence
      data.toEquation587ExactRegularRepresentativeSequence).Line → Boltzmann.PhasePoint d) :
    (∏ line, |fA
      (((((equation588CandidateLayerData data.toEquation587ExactRegularRepresentativeSequence).startLayer
        line).1 - 1 : ℕ) : ℝ≥0) * tau.1) (z line)|) =
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        ∏ line : {line : (data.pieces piece).1.data.incidence.Line //
          (data.pieces piece).1.labels line ∉ data.roots (equation587PreviousRootIndex piece)},
          |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
            (z (equation588PieceLineToCandidateRaw data.toEquation587ExactRegularRepresentativeSequence
              piece line.1))|) *
      ∏ initial : Equation589InitialBoundaryLabel data,
        |fA 0 (z (equation588PieceLineToCandidateRaw
          data.toEquation587ExactRegularRepresentativeSequence (equation588FirstPositiveLayer ell)
          (equation589InitialBoundaryLine data initial)))| := by
  classical
  rw [← (pieceBirthEquivCandidateLine data).prod_comp]
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]
  congr 1
  · apply Finset.prod_congr rfl
    intro piece _
    apply Finset.prod_congr rfl
    intro line _
    rw [pieceBirth_startLayer]
    rfl
  · apply Finset.prod_congr rfl
    intro initial _
    rw [pieceBirth_startLayer]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
    rfl

end
end Boltzmann.HardSphere.Section5Equation588
