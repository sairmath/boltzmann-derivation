module

public import Boltzmann.HardSphere.Section5InitialGainGeometricHistoryProduct

/-!
# Actual corrected history and native nonroot volume coordinates

The corrected source retains the original recursive history carriers and
literal piece lines. The existing finite-pi / Fin.snoc chart proves that
its piece nonroot product is the same volume space as its joint history.
The terminal chart reads the actual terminal H without changing labels.
These coordinate readers feed the full regular and appended error PAPER
majorants; no new dynamics or geometric integral interchange is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourceHistoryCoordinates

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5InitialGainRecursiveSource
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainFullSourcePaperHistory Section5InitialGainPaperHistoryGeometricReadback
open Section5InitialGainGeometricHistoryProduct Section15StructuralEngine
open Section5GeometricCSourceWeight Section5ExceptionalTerminalPositiveIntegral
open Section5GeometricOperatorProduct Section5SourcePieceForestIntegral
open Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators ENNReal

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (choice : SourceChoice (normalizedSections parameters) ell.1 H)

private abbrev source := sequence (normalizedSections parameters) choice
private abbrev structural := Section15StructuralSequence.ofRegular (source choice)
private abbrev whole := Section15StructuralEngine.equation588CandidateMoleculeData (structural choice)
private abbrev raw (piece : PositiveCumulantLayerIndex ell.1) :=
  Section15StructuralEngine.equation588PieceLineToCandidateRaw (structural choice) piece

private def pieceIndex (n : ℕ) (bounded : n + 1 ≤ ell.1) : PositiveCumulantLayerIndex ell.1 :=
  ⟨n + 1, Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le n), bounded⟩⟩

variable (full : ∀ piece, ((source choice).pieces piece).1.data.IsFull)
  (positiveH : ∀ label ∈ H, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (normalizedSections parameters) choice).Edge → InitialLinkBoundaryConvention)

private abbrev historyCarrier {X R : Type*} (_kernel : X × R → ℝ) := R
private abbrev History (n : ℕ) (bounded : n ≤ ell.1) :=
  historyCarrier (geometricHistoryKernel choice full positiveH hd positive tau fA boundary n bounded)
private abbrev NativeNonroot (piece : PositiveCumulantLayerIndex ell.1) :=
  MoleculeNonrootConfiguration d ((source choice).pieces piece).1.data
private abbrev FinHistory (n : ℕ) (bounded : n ≤ ell.1) :=
  ∀ index : Fin n, NativeNonroot (d := d) choice
    (pieceIndex index.1 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le index.2 bounded)))

private def splitLast (n : ℕ) (bounded : n + 1 ≤ ell.1) :
    FinHistory (d := d) choice (n + 1) bounded ≃ᵐ
      NativeNonroot (d := d) choice (pieceIndex n bounded) ×
        FinHistory (d := d) choice n ((Nat.le_succ n).trans bounded) := by
  let family := fun index : Fin (n + 1) => NativeNonroot (d := d) choice
    (pieceIndex index.1 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le index.2 bounded)))
  refine
    { toEquiv := (Fin.snocEquiv family).symm
      measurable_toFun := ?_
      measurable_invFun := ?_ }
  · exact (measurable_pi_apply (Fin.last n)).prodMk
      (measurable_pi_iff.mpr (fun index : Fin n => measurable_pi_apply index.castSucc))
  · apply measurable_pi_iff.mpr
    intro index
    change Measurable (fun paired : family (Fin.last n) × ((index : Fin n) → family index.castSucc) =>
      Fin.snoc paired.2 paired.1 index)
    refine Fin.lastCases ?_ (fun index => ?_) index
    · simpa only [Fin.snoc_last] using
        (measurable_fst : Measurable (fun paired : family (Fin.last n) ×
          ((index : Fin n) → family index.castSucc) => paired.1))
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply index).comp measurable_snd

private theorem splitLast_preserving (n : ℕ) (bounded : n + 1 ≤ ell.1) :
    MeasurePreserving (splitLast (d := d) choice n bounded)
      (volume : Measure (FinHistory (d := d) choice (n + 1) bounded))
      ((volume : Measure (NativeNonroot (d := d) choice (pieceIndex n bounded))).prod
        (volume : Measure (FinHistory (d := d) choice n ((Nat.le_succ n).trans bounded)))) := by
  let family := fun index : Fin (n + 1) => NativeNonroot (d := d) choice
    (pieceIndex index.1 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le index.2 bounded)))
  have preserving : MeasurePreserving
      (fun z : (∀ index : Fin (n + 1), family index) =>
        (z (Fin.last n), fun index : Fin n => z ((Fin.last n).succAbove index)))
      (volume : Measure (∀ index : Fin (n + 1), family index))
      ((volume : Measure (family (Fin.last n))).prod
        (volume : Measure (∀ index : Fin n, family ((Fin.last n).succAbove index)))) :=
    volume_preserving_piFinSuccAbove family (Fin.last n)
  rw [Fin.succAbove_last] at preserving
  exact preserving

private theorem splitLast_read (n : ℕ) (bounded : n + 1 ≤ ell.1)
    (z : FinHistory (d := d) choice (n + 1) bounded) :
    splitLast (d := d) choice n bounded z = (z (Fin.last n), fun index : Fin n => z index.castSucc) :=
  rfl

private def historyChart : (n : ℕ) → (bounded : n ≤ ell.1) →
    FinHistory (d := d) choice n bounded ≃ᵐ
      History choice full positiveH hd positive tau fA boundary n bounded
  | 0, _ => MeasurableEquiv.ofUniqueOfUnique _ PUnit
  | n + 1, bounded => (splitLast choice n bounded).trans
      ((MeasurableEquiv.refl _).prodCongr (historyChart n ((Nat.le_succ n).trans bounded)))

private theorem historyChart_preserving (n : ℕ) (bounded : n ≤ ell.1) :
    MeasurePreserving (historyChart choice full positiveH hd positive tau fA boundary n bounded)
      (volume : Measure (FinHistory (d := d) choice n bounded))
      (volume : Measure (History choice full positiveH hd positive tau fA boundary n bounded)) := by
  induction n with
  | zero =>
      refine ⟨(historyChart choice full positiveH hd positive tau fA boundary 0 bounded).measurable, ?_⟩
      rw [Measure.volume_pi_eq_dirac, Measure.map_dirac'
        (historyChart choice full positiveH hd positive tau fA boundary 0 bounded).measurable]
      rfl
  | succ n ih =>
      exact ((MeasurePreserving.id (volume : Measure (NativeNonroot (d := d) choice (pieceIndex n bounded)))).prod
        (ih ((Nat.le_succ n).trans bounded))).comp (splitLast_preserving choice n bounded)

private def projectedHistory (n : ℕ) (bounded : n ≤ ell.1)
    (z : Configuration d (whole choice).incidence.lineCount) : FinHistory (d := d) choice n bounded :=
  fun index line => z (raw choice
    (pieceIndex index.1 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le index.2 bounded))) line.1).val

private theorem historyChart_read (n : ℕ) (bounded : n ≤ ell.1)
    (z : Configuration d (whole choice).incidence.lineCount) :
    (fullSourcePrefixHistoryCoordinates choice full positiveH hd positive tau fA boundary n bounded z).2 =
      historyChart choice full positiveH hd positive tau fA boundary n bounded
        (projectedHistory choice n bounded z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change ((fun line => z (raw choice (pieceIndex n bounded) line.1).val),
        (fullSourcePrefixHistoryCoordinates choice full positiveH hd positive tau fA boundary n
          ((Nat.le_succ n).trans bounded) z).2) =
        ((MeasurableEquiv.refl _).prodCongr
          (historyChart choice full positiveH hd positive tau fA boundary n ((Nat.le_succ n).trans bounded)))
            (splitLast choice n bounded (projectedHistory choice (n + 1) bounded z))
      rw [splitLast_read]
      apply Prod.ext
      · rfl
      · exact ih ((Nat.le_succ n).trans bounded)

private def piecesEquiv : Fin ell.1 ≃ PositiveCumulantLayerIndex ell.1 where
  toFun index := pieceIndex index.1 (Nat.succ_le_of_lt index.2)
  invFun piece := ⟨piece.1 - 1, by
    have bounds := Finset.mem_Icc.mp piece.2
    omega⟩
  left_inv index := Fin.ext (by simp only [pieceIndex, Nat.add_sub_cancel])
  right_inv piece := Subtype.ext (by have bounds := Finset.mem_Icc.mp piece.2; dsimp [pieceIndex]; omega)

/-- The actual finite product of piece nonroot variables, in the corrected
recursive history order. -/
def fullSourcePiecesToHistory :
    (∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) ≃ᵐ
      History choice full positiveH hd positive tau fA boundary ell.1 le_rfl := by
  let enumerate : (∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) ≃ᵐ
      FinHistory (d := d) choice ell.1 le_rfl :=
    (MeasurableEquiv.piCongrLeft (NativeNonroot (d := d) choice) (piecesEquiv (ell := ell) (d := d))).symm
  exact enumerate.trans (historyChart choice full positiveH hd positive tau fA boundary ell.1 le_rfl)

/-- Reordering the unchanged physical variables preserves their volume. -/
theorem measurePreserving_fullSourcePiecesToHistory :
    MeasurePreserving (fullSourcePiecesToHistory choice full positiveH hd positive tau fA boundary)
      (volume : Measure (∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece))
      (volume : Measure (History choice full positiveH hd positive tau fA boundary ell.1 le_rfl)) := by
  let enumerate : (∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) ≃ᵐ
      FinHistory (d := d) choice ell.1 le_rfl :=
    (MeasurableEquiv.piCongrLeft (NativeNonroot (d := d) choice) (piecesEquiv (ell := ell) (d := d))).symm
  have enumerateMP : MeasurePreserving enumerate
      (volume : Measure (∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece))
      (volume : Measure (FinHistory (d := d) choice ell.1 le_rfl)) :=
    (volume_measurePreserving_piCongrLeft (NativeNonroot (d := d) choice)
      (piecesEquiv (ell := ell) (d := d))).symm _
  exact (historyChart_preserving choice full positiveH hd positive tau fA boundary ell.1 le_rfl).comp enumerateMP

private def terminalNames :
    RootLine ((source choice).pieces (equation587TerminalPositiveLayer ell)).1.data.layers ≃
      {label : ℕ // label ∈ (source choice).roots (equation587TerminalRootIndex ell)} :=
  (LineLabeling.rootLineEquivRootLabelSet ((source choice).pieces (equation587TerminalPositiveLayer ell)).1).trans
    (Equiv.subtypeEquivRight (fun label => by
      rw [(source choice).piece_rootLabelSet_eq, equation587CurrentRootIndex_terminal]))

private def terminalToH :
    {label : ℕ // label ∈ (source choice).roots (equation587TerminalRootIndex ell)} ≃
      {label : ℕ // label ∈ H} :=
  Equiv.subtypeEquivRight (fun _ => by rw [(source choice).terminalRoot_eq])

private def terminalRootEquiv :
    RootLine ((source choice).pieces (equation587TerminalPositiveLayer ell)).1.data.layers ≃
      RootLine (whole choice).layers :=
  (Section15StructuralEngine.equation588TerminalRootLineEquivCandidateRootLines (structural choice)).trans
    (Equiv.subtypeEquivRight (fun line => (whole choice).layers.mem_rootLines line))

private def wholeRootNames : RootLine (whole choice).layers ≃ {label : ℕ // label ∈ H} :=
  (terminalRootEquiv choice).symm.trans ((terminalNames choice).trans (terminalToH choice))

/-- The literal terminal H labels in the native whole-root chart. -/
def fullSourceLiteralRootChart : LabelConfiguration d H ≃ᵐ MoleculeRootConfiguration d (whole choice) :=
  MeasurableEquiv.piCongrLeft (fun _ : RootLine (whole choice).layers => PhasePoint d) (wholeRootNames choice).symm

/-- The actual terminal-label chart preserves volume. -/
theorem measurePreserving_fullSourceLiteralRootChart :
    MeasurePreserving (fullSourceLiteralRootChart (d := d) choice)
      (volume : Measure (LabelConfiguration d H))
      (volume : Measure (MoleculeRootConfiguration d (whole choice))) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : RootLine (whole choice).layers => PhasePoint d) (wholeRootNames choice).symm

/-- The terminal chart uses exactly the original terminal label reader. -/
theorem fullSourceLiteralRootChart_apply (root : LabelConfiguration d H) (line : RootLine (whole choice).layers) :
    fullSourceLiteralRootChart choice root line = root (wholeRootNames choice line) := by
  have read := MeasurableEquiv.piCongrLeft_apply_apply (wholeRootNames choice).symm
    (β := fun _ : RootLine (whole choice).layers => PhasePoint d) root (wholeRootNames choice line)
  rw [Equiv.symm_apply_apply] at read
  exact read

private theorem terminalReader (z : Configuration d (whole choice).incidence.lineCount) :
    (fullSourceHistoryCoordinates choice full positiveH hd positive tau fA boundary z).1 =
      fun label => z (raw choice (equation587TerminalPositiveLayer ell)
        ((terminalNames choice).symm label).1).val := by
  rcases ell with ⟨level, bounded⟩
  cases level with
  | zero => have lower := (Finset.mem_Icc.mp bounded).1; omega
  | succ n => rfl

/-- Assembling native whole coordinates recovers the same literal terminal
configuration used by the corrected PAPER source. -/
theorem fullSourceTerminalRoot_readback (root : LabelConfiguration d H)
    (nonroot : MoleculeNonrootConfiguration d (whole choice)) :
    (fullSourceHistoryCoordinates choice full positiveH hd positive tau fA boundary
      (assembleMoleculeConfiguration Identity.equivFin (fullSourceLiteralRootChart choice root, nonroot))).1 =
      Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) root := by
  rw [terminalReader]
  funext label
  let line := (terminalNames choice).symm label
  change assembleMoleculeConfiguration Identity.equivFin (fullSourceLiteralRootChart choice root, nonroot)
    (Identity.equivFin (terminalRootEquiv choice line).1) = root (terminalToH choice label)
  rw [assembleMoleculeConfiguration_root_apply, fullSourceLiteralRootChart_apply]
  change root (terminalToH choice (terminalNames choice
    ((terminalRootEquiv choice).symm (terminalRootEquiv choice line)))) = _
  rw [Equiv.symm_apply_apply]
  change root (terminalToH choice (terminalNames choice ((terminalNames choice).symm label))) = _
  rw [Equiv.apply_symm_apply]

/-- Any existing structural nonroot chart with its genuine owner equation
reads the terminal labels and the complete corrected recursive history. -/
theorem fullSourceHistoryCoordinates_read
    (coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) ≃ᵐ
      MoleculeNonrootConfiguration d (whole choice))
    (owners : ∀ z piece (line : NonrootLine ((source choice).pieces piece).1.data.layers),
      ∃ target : NonrootLine (whole choice).layers,
        target.1 = raw choice piece line.1 ∧ coordinates z target = z piece line)
    (root : LabelConfiguration d H)
    (z : ∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) :
    fullSourceHistoryCoordinates choice full positiveH hd positive tau fA boundary
      (assembleMoleculeConfiguration Identity.equivFin (fullSourceLiteralRootChart choice root, coordinates z)) =
      (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) root,
        fullSourcePiecesToHistory choice full positiveH hd positive tau fA boundary z) := by
  apply Prod.ext
  · exact fullSourceTerminalRoot_readback choice full positiveH hd positive tau fA boundary root (coordinates z)
  · change (fullSourcePrefixHistoryCoordinates choice full positiveH hd positive tau fA boundary ell.1 le_rfl
      (assembleMoleculeConfiguration Identity.equivFin (fullSourceLiteralRootChart choice root, coordinates z))).2 = _
    rw [historyChart_read]
    change historyChart choice full positiveH hd positive tau fA boundary ell.1 le_rfl
      (projectedHistory choice ell.1 le_rfl
        (assembleMoleculeConfiguration Identity.equivFin (fullSourceLiteralRootChart choice root, coordinates z))) =
      historyChart choice full positiveH hd positive tau fA boundary ell.1 le_rfl
        ((MeasurableEquiv.piCongrLeft (NativeNonroot (d := d) choice) (piecesEquiv (ell := ell) (d := d))).symm z)
    congr 1
    funext index line
    let piece := pieceIndex index.1 (Nat.succ_le_of_lt index.2)
    obtain ⟨target, named, read⟩ := owners z piece line
    change assembleMoleculeConfiguration Identity.equivFin (fullSourceLiteralRootChart choice root, coordinates z)
      (Identity.equivFin (raw choice piece line.1)) = z piece line
    rw [← named, assembleMoleculeConfiguration_nonroot_apply, read]

/-- The original piece owners read the same corrected recursive history.
This is also the prefix chart consumed by an appended error terminal. -/
theorem fullSourcePiecesToHistory_read
    (z : Configuration d (whole choice).incidence.lineCount) :
    (fullSourceHistoryCoordinates choice full positiveH hd positive tau fA boundary z).2 =
      fullSourcePiecesToHistory choice full positiveH hd positive tau fA boundary
        (fun piece line => z (raw choice piece line.1).val) := by
  change (fullSourcePrefixHistoryCoordinates choice full positiveH hd positive tau fA boundary ell.1 le_rfl z).2 = _
  rw [historyChart_read]
  rfl

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourceHistoryCoordinates
