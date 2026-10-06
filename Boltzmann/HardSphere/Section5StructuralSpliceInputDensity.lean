module

public import Boltzmann.HardSphere.Equation588CandidateCrossingRootEquiv
public import Boltzmann.HardSphere.Equation588CandidateMoleculeData

/-!
# Original birth-density factors on the actual structural splice

Locked source: (5.89)--(5.91) and the error modification following (5.95),
printed pages 58--59 of arXiv:2408.07818v3.

The actual candidate's start-layer map identifies each source line outside
H_(k-1) with a unique birth at k. Every other first occurrence belongs to
the literal H0 boundary. Exact adjacent interfaces, fixed-piece injectivity
and least occurrence establish a bijection before the original density
product is reindexed. No terminal regularity, top root descent, global
same-label kernel, cardinality-based identification or given bijection is
used. All birth times remain (k-1) tau and H0 retains time zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceDensity
open Boltzmann.Molecule
open scoped BigOperators NNReal
noncomputable section

private def previousLayer {ell : ℕ} (k : PositiveCumulantLayerIndex ell)
    (hk : k.1 ≠ 1) : PositiveCumulantLayerIndex ell :=
  ⟨k.1 - 1, Finset.mem_Icc.mpr ⟨by
    have := (Finset.mem_Icc.mp k.2).1
    omega
  , by
    have := (Finset.mem_Icc.mp k.2).2
    omega⟩⟩

private theorem previousLayer_succ {ell : ℕ} (k : PositiveCumulantLayerIndex ell)
    (hk : k.1 ≠ 1) : (previousLayer k hk).1 + 1 = k.1 := by
  have := (Finset.mem_Icc.mp k.2).1
  change k.1 - 1 + 1 = k.1
  omega

private theorem previousCurrent_eq {ell : ℕ} (k : PositiveCumulantLayerIndex ell)
    (hk : k.1 ≠ 1) : equation587CurrentRootIndex (previousLayer k hk) =
      equation587PreviousRootIndex k :=
  equation587CurrentRootIndex_eq_previousRootIndex_of_succ _ _ (previousLayer_succ k hk)

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (data : Section15StructuralSequence parameters ell H)

private abbrev Retained :=
  Σ piece : PositiveCumulantLayerIndex ell.1,
    {line : (data.pieces piece).1.data.incidence.Line //
      (data.pieces piece).1.labels line ∉ data.roots (equation587PreviousRootIndex piece)}

private abbrev Initial := {label : ℕ // label ∈ data.roots (equation588ZeroRootIndex ell)}

private theorem initialBoundarySubset : data.roots (equation588ZeroRootIndex ell) ⊆
    (data.pieces (equation588FirstPositiveLayer ell)).1.labels.labelSet := by
  rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
  exact data.previousRoot_subset_labelSet _

private def initialBoundaryLine (label : Initial data) :
    (data.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line :=
  (((data.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv
    (data.roots (equation588ZeroRootIndex ell)) (initialBoundarySubset data)).symm label).1

private theorem initialBoundaryLine_label (label : Initial data) :
    (data.pieces (equation588FirstPositiveLayer ell)).1.labels
      (initialBoundaryLine data label) = label.1 :=
  (data.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv_symm_label
    _ (initialBoundarySubset data) label

private abbrev Birth := Retained data ⊕ Initial data

private def birthLine : Birth data → (equation588CandidateRawIncidence data).Line
  | .inl retained => equation588PieceLineToCandidateRaw data retained.1 retained.2.1
  | .inr initial => equation588PieceLineToCandidateRaw data
      (equation588FirstPositiveLayer ell) (initialBoundaryLine data initial)

/-- Every first-piece occurrence really starts at the original layer one. -/
private theorem firstPiece_startLayer
    (line : (data.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line) :
    ((equation588CandidateLayerData data).startLayer
      (equation588PieceLineToCandidateRaw data
        (equation588FirstPositiveLayer ell) line)).1 = 1 := by
  have occurring := equation588PieceLineToCandidateRaw_lineOccursAt
    data (equation588FirstPositiveLayer ell) line
  have lower := (Finset.mem_Icc.mp
    ((equation588CandidateLayerData data).startLayer
      (equation588PieceLineToCandidateRaw data
        (equation588FirstPositiveLayer ell) line)).2).1
  have upper : ((equation588CandidateLayerData
      data).startLayer
        (equation588PieceLineToCandidateRaw data
          (equation588FirstPositiveLayer ell) line)).1 ≤ 1 := occurring.1
  exact Nat.le_antisymm upper lower

/-- A piece line not descending from the previous displayed roots is born
at THIS piece, as a statement about the native candidate's actual start layer. -/
private theorem retainedPiece_startLayer
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (data.pieces piece).1.data.incidence.Line)
    (notPrevious : (data.pieces piece).1.labels line ∉
      data.roots (equation587PreviousRootIndex piece)) :
    ((equation588CandidateLayerData data).startLayer
      (equation588PieceLineToCandidateRaw data
        piece line)).1 = piece.1 := by
  let sequence := data
  let raw := equation588PieceLineToCandidateRaw sequence piece line
  let layers := equation588CandidateLayerData sequence
  have occurring := equation588PieceLineToCandidateRaw_lineOccursAt sequence piece line
  have startLe : (layers.startLayer raw).1 ≤ piece.1 := occurring.1
  apply Nat.le_antisymm startLe
  by_contra notLe
  have startLt : (layers.startLayer raw).1 < piece.1 := Nat.lt_of_not_ge notLe
  have lower : 1 ≤ (layers.startLayer raw).1 := (Finset.mem_Icc.mp (layers.startLayer raw).2).1
  have notFirst : piece.1 ≠ 1 := by omega
  let previous := previousLayer piece notFirst
  have adjacent : previous.1 + 1 = piece.1 :=
    previousLayer_succ piece notFirst
  have crossing : layers.LineCrossesAt raw (equation588CandidatePieceLayer previous) := by
    refine ⟨?_, ?_⟩
    · change (layers.startLayer raw).1 ≤ previous.1
      omega
    · cases finish : layers.finishLayer raw with
      | rootSentinel => trivial
      | physical finishLayer =>
          have endLe : piece.1 ≤ finishLayer.1 := by
            simpa only [layers, raw, finish, FinishLayer.Contains,
              equation588CandidatePieceLayer] using occurring.2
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
    previousCurrent_eq piece notFirst] using member


private theorem birthLine_start (birth : Birth data) :
    ((equation588CandidateLayerData data).startLayer (birthLine data birth)).1 =
      match birth with
      | .inl retained => retained.1.1
      | .inr _ => 1 := by
  cases birth with
  | inl retained => exact retainedPiece_startLayer data retained.1 retained.2.1 retained.2.2
  | inr initial => exact firstPiece_startLayer data (initialBoundaryLine data initial)

private theorem retained_ne_initial (retained : Retained data) (initial : Initial data) :
    birthLine data (.inl retained) ≠ birthLine data (.inr initial) := by
  intro same
  have start := congrArg (fun raw => ((equation588CandidateLayerData data).startLayer raw).1) same
  rw [birthLine_start, birthLine_start] at start
  have pieceEq : retained.1 = equation588FirstPositiveLayer ell := Subtype.ext start
  rcases retained with ⟨piece, line, notPrevious⟩
  dsimp only at pieceEq
  cases pieceEq
  have lineEq := equation588PieceLineToCandidateRaw_injective data
    (equation588FirstPositiveLayer ell) same
  change line = initialBoundaryLine data initial at lineEq
  apply notPrevious
  rw [lineEq, initialBoundaryLine_label, equation588PreviousRootIndex_first_eq_zeroRootIndex]
  exact initial.2

private theorem birthLine_injective : Function.Injective (birthLine data) := by
  intro first second same
  cases first with
  | inl first =>
      cases second with
      | inl second =>
          have start := congrArg
            (fun raw => ((equation588CandidateLayerData data).startLayer raw).1) same
          rw [birthLine_start, birthLine_start] at start
          have pieceEq : first.1 = second.1 := Subtype.ext start
          rcases first with ⟨firstPiece, firstLine⟩
          rcases second with ⟨secondPiece, secondLine⟩
          dsimp only at pieceEq
          cases pieceEq
          have lineEq : firstLine = secondLine := Subtype.ext
            (equation588PieceLineToCandidateRaw_injective data firstPiece same)
          cases lineEq
          rfl
      | inr initial => exact False.elim (retained_ne_initial data first initial same)
  | inr first =>
      cases second with
      | inl retained => exact False.elim (retained_ne_initial data retained first same.symm)
      | inr second =>
          have lineEq := equation588PieceLineToCandidateRaw_injective data
            (equation588FirstPositiveLayer ell) same
          have labelEq := congrArg (data.pieces (equation588FirstPositiveLayer ell)).1.labels lineEq
          rw [initialBoundaryLine_label, initialBoundaryLine_label] at labelEq
          exact congrArg Sum.inr (Subtype.ext labelEq)

private theorem firstOccurrence_previous_forces_first
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (data.pieces piece).1.data.incidence.Line)
    (start : ((equation588CandidateLayerData data).startLayer
      (equation588PieceLineToCandidateRaw data piece line)).1 = piece.1)
    (member : (data.pieces piece).1.labels line ∈
      data.roots (equation587PreviousRootIndex piece)) : piece.1 = 1 := by
  by_contra notFirst
  let previous := previousLayer piece notFirst
  have adjacent : previous.1 + 1 = piece.1 := previousLayer_succ piece notFirst
  let target : {target : (data.pieces piece).1.data.incidence.Line //
      target ∈ (data.pieces piece).1.labels.linesLabeledBy
        (data.roots (equation587CurrentRootIndex previous))} :=
    ⟨line, ((data.pieces piece).1.labels.mem_linesLabeledBy _ line).mpr (by
      rw [previousCurrent_eq]
      exact member)⟩
  let root := (data.interfaceLineEquiv previous piece adjacent).symm target
  have rootImage : (data.interfaceLineEquiv previous piece adjacent root).1 = line :=
    congrArg Subtype.val ((data.interfaceLineEquiv previous piece adjacent).apply_symm_apply target)
  have same : equation588PieceLineToCandidateRaw data previous root.1 =
      equation588PieceLineToCandidateRaw data piece line := by
    calc
      _ = equation588PieceLineToCandidateRaw data piece
          (data.interfaceLineEquiv previous piece adjacent root).1 :=
        congrArg (equation588PushoutLineEquivIdentity data)
          (equation588PushoutLineMk_interface_eq data previous piece adjacent root)
      _ = _ := by rw [rootImage]
  have occurs := (equation588PieceLineToCandidateRaw_lineOccursAt data previous root.1).1
  rw [same, start] at occurs
  change piece.1 ≤ piece.1 - 1 at occurs
  have lower := (Finset.mem_Icc.mp piece.2).1
  omega

private theorem birthLine_surjective : Function.Surjective (birthLine data) := by
  intro raw
  let owner := (equation588PushoutLineEquivIdentity data).symm raw
  let first := (equation588PushoutLineOccurrenceEquivIndex data owner).symm
    (equation588FirstOccurrenceIndex data owner)
  have firstPiece : first.1.1 = (equation588FirstOccurrenceIndex data owner).1 :=
    equation588PushoutLineOccurrenceEquivIndex_symm_piece data owner _
  have rawEq : equation588PieceLineToCandidateRaw data first.1.1 first.1.2 = raw := by
    change equation588PushoutLineEquivIdentity data
      (equation588PushoutLineMk data first.1) = raw
    rw [first.2]
    exact (equation588PushoutLineEquivIdentity data).apply_symm_apply raw
  have start : ((equation588CandidateLayerData data).startLayer
      (equation588PieceLineToCandidateRaw data first.1.1 first.1.2)).1 = first.1.1.1 := by
    rw [rawEq]
    change (equation588FirstOccurrenceIndex data owner).1.1 = first.1.1.1
    exact (congrArg Subtype.val firstPiece).symm
  by_cases previous : (data.pieces first.1.1).1.labels first.1.2 ∈
      data.roots (equation587PreviousRootIndex first.1.1)
  · have pieceEq : first.1.1 = equation588FirstPositiveLayer ell :=
      Subtype.ext (firstOccurrence_previous_forces_first data first.1.1 first.1.2 start previous)
    obtain ⟨⟨piece, line⟩, source⟩ := first
    dsimp only at pieceEq previous rawEq
    cases pieceEq
    have member : (data.pieces (equation588FirstPositiveLayer ell)).1.labels line ∈
        data.roots (equation588ZeroRootIndex ell) := by
      simpa only [equation588PreviousRootIndex_first_eq_zeroRootIndex] using previous
    let initial : Initial data := ⟨(data.pieces (equation588FirstPositiveLayer ell)).1.labels line, member⟩
    refine ⟨.inr initial, ?_⟩
    have lineEq : initialBoundaryLine data initial = line :=
      (data.pieces (equation588FirstPositiveLayer ell)).1.labels.injective
        (initialBoundaryLine_label data initial)
    change equation588PieceLineToCandidateRaw data _ (initialBoundaryLine data initial) = raw
    rw [lineEq]
    exact rawEq
  · exact ⟨.inl ⟨first.1.1, ⟨first.1.2, previous⟩⟩, rawEq⟩

private def birthEquiv : Birth data ≃ (equation588CandidateRawIncidence data).Line :=
  Equiv.ofBijective (birthLine data) ⟨birthLine_injective data, birthLine_surjective data⟩

/-- The original birth-line bijection, retained as a coordinate chart for
actual structural splice consumers. Its two branches are the same native
retained-piece lines and literal H0 labels used in the density proof. -/
def structuralBirthLineEquiv :
    ((Σ piece : PositiveCumulantLayerIndex ell.1,
      {line : (data.pieces piece).1.data.incidence.Line //
        (data.pieces piece).1.labels line ∉
          data.roots (equation587PreviousRootIndex piece)}) ⊕
      {label : ℕ // label ∈ data.roots (equation588ZeroRootIndex ell)}) ≃
      (equation588CandidateRawIncidence data).Line :=
  birthEquiv data

/-- The genuine structural/error splice has precisely the original density
factors: one factor at time (k-1) tau for each newly born line and one factor
at time zero for each literal H0 label, using its actual first-piece line. -/
theorem structuralSplice_inputDensity_product_eq
    (d : ℕ) (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (z : (equation588CandidateRawIncidence data).Line → Boltzmann.PhasePoint d) :
    let initialLine := ((data.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv
      (data.roots (equation588ZeroRootIndex ell)) (by
        rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
        exact data.previousRoot_subset_labelSet _)).symm
    (∏ line, |fA
      (((((equation588CandidateLayerData data).startLayer line).1 - 1 : ℕ) : ℝ≥0) * tau.1)
      (z line)|) =
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        ∏ line : {line : (data.pieces piece).1.data.incidence.Line //
          (data.pieces piece).1.labels line ∉ data.roots (equation587PreviousRootIndex piece)},
          |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
            (z (equation588PieceLineToCandidateRaw data piece line.1))|) *
      ∏ initial : {label : ℕ // label ∈ data.roots (equation588ZeroRootIndex ell)},
        |fA 0 (z (equation588PieceLineToCandidateRaw data (equation588FirstPositiveLayer ell)
          (initialLine initial).1))| := by
  classical
  dsimp only
  rw [← (birthEquiv data).prod_comp]
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]
  congr 1
  · apply Finset.prod_congr rfl
    intro piece _
    apply Finset.prod_congr rfl
    intro line _
    change |fA (((((equation588CandidateLayerData data).startLayer
      (birthLine data (.inl ⟨piece, line⟩))).1 - 1 : ℕ) : ℝ≥0) * tau.1) _| = _
    rw [birthLine_start]
    rfl
  · apply Finset.prod_congr rfl
    intro initial _
    change |fA (((((equation588CandidateLayerData data).startLayer
      (birthLine data (.inr initial))).1 - 1 : ℕ) : ℝ≥0) * tau.1) _| = _
    rw [birthLine_start]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
    rfl

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceDensity

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceDensity

open Boltzmann.Molecule

/-- A retained source line begins at its actual source piece in the structural splice. -/
theorem structuralRetainedPiece_startLayer
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Section15StructuralSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (data.pieces piece).1.data.incidence.Line)
    (notPrevious : (data.pieces piece).1.labels line ∉
      data.roots (equation587PreviousRootIndex piece)) :
    ((equation588CandidateLayerData data).startLayer
      (equation588PieceLineToCandidateRaw data piece line)).1 = piece.1 :=
  retainedPiece_startLayer data piece line notPrevious

end Boltzmann.HardSphere.Section15StructuralEngine.Section5SpliceDensity
