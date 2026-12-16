module

public import Boltzmann.HardSphere.Section5FullSourceGeometricHistoryProduct

/-!
# The original full PAPER source bounded by the same geometric whole Q

The actual recursive PAPER history is a finite product of the original
piece nonroot spaces. Standard finite-pi volume equivalences identify that
product with the already constructed structural nonroot coordinates. The
pointwise history/product reader is applied before the positive integral;
no geometric measurability or integrability premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullSourceGeometricHistoryIntegral

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Section5FullSourcePaperHistory Section5FullSourcePaperHistoryGeometricReadback
open Section5FullSourceGeometricHistoryProduct Section15StructuralEngine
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

private def piecesToHistory :
    (∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) ≃ᵐ
      History choice full positiveH hd positive tau fA boundary ell.1 le_rfl := by
  let enumerate : (∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) ≃ᵐ
      FinHistory (d := d) choice ell.1 le_rfl :=
    (MeasurableEquiv.piCongrLeft (NativeNonroot (d := d) choice) (piecesEquiv (ell := ell) (d := d))).symm
  exact enumerate.trans (historyChart choice full positiveH hd positive tau fA boundary ell.1 le_rfl)

private theorem piecesToHistory_preserving :
    MeasurePreserving (piecesToHistory choice full positiveH hd positive tau fA boundary)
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

private def literalRootChart : LabelConfiguration d H ≃ᵐ MoleculeRootConfiguration d (whole choice) :=
  MeasurableEquiv.piCongrLeft (fun _ : RootLine (whole choice).layers => PhasePoint d) (wholeRootNames choice).symm

private theorem literalRoot_preserving :
    MeasurePreserving (literalRootChart (d := d) choice)
      (volume : Measure (LabelConfiguration d H))
      (volume : Measure (MoleculeRootConfiguration d (whole choice))) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : RootLine (whole choice).layers => PhasePoint d) (wholeRootNames choice).symm

private theorem literalRoot_read (root : LabelConfiguration d H) (line : RootLine (whole choice).layers) :
    literalRootChart choice root line = root (wholeRootNames choice line) := by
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

private theorem terminalRoot_readback (root : LabelConfiguration d H)
    (nonroot : MoleculeNonrootConfiguration d (whole choice)) :
    (fullSourceHistoryCoordinates choice full positiveH hd positive tau fA boundary
      (assembleMoleculeConfiguration Identity.equivFin (literalRootChart choice root, nonroot))).1 =
      Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) root := by
  rw [terminalReader]
  funext label
  let line := (terminalNames choice).symm label
  change assembleMoleculeConfiguration Identity.equivFin (literalRootChart choice root, nonroot)
    (Identity.equivFin (terminalRootEquiv choice line).1) = root (terminalToH choice label)
  rw [assembleMoleculeConfiguration_root_apply, literalRoot_read]
  change root (terminalToH choice (terminalNames choice
    ((terminalRootEquiv choice).symm (terminalRootEquiv choice line)))) = _
  rw [Equiv.symm_apply_apply]
  change root (terminalToH choice (terminalNames choice ((terminalNames choice).symm label))) = _
  rw [Equiv.apply_symm_apply]

private theorem coordinates_read
    (coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) ≃ᵐ
      MoleculeNonrootConfiguration d (whole choice))
    (owners : ∀ z piece (line : NonrootLine ((source choice).pieces piece).1.data.layers),
      ∃ target : NonrootLine (whole choice).layers,
        target.1 = raw choice piece line.1 ∧ coordinates z target = z piece line)
    (root : LabelConfiguration d H)
    (z : ∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) :
    fullSourceHistoryCoordinates choice full positiveH hd positive tau fA boundary
      (assembleMoleculeConfiguration Identity.equivFin (literalRootChart choice root, coordinates z)) =
      (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) root,
        piecesToHistory choice full positiveH hd positive tau fA boundary z) := by
  apply Prod.ext
  · exact terminalRoot_readback choice full positiveH hd positive tau fA boundary root (coordinates z)
  · change (fullSourcePrefixHistoryCoordinates choice full positiveH hd positive tau fA boundary ell.1 le_rfl
      (assembleMoleculeConfiguration Identity.equivFin (literalRootChart choice root, coordinates z))).2 = _
    rw [historyChart_read]
    change historyChart choice full positiveH hd positive tau fA boundary ell.1 le_rfl
      (projectedHistory choice ell.1 le_rfl
        (assembleMoleculeConfiguration Identity.equivFin (literalRootChart choice root, coordinates z))) =
      historyChart choice full positiveH hd positive tau fA boundary ell.1 le_rfl
        ((MeasurableEquiv.piCongrLeft (NativeNonroot (d := d) choice) (piecesEquiv (ell := ell) (d := d))).symm z)
    congr 1
    funext index line
    let piece := pieceIndex index.1 (Nat.succ_le_of_lt index.2)
    obtain ⟨target, named, read⟩ := owners z piece line
    change assembleMoleculeConfiguration Identity.equivFin (literalRootChart choice root, coordinates z)
      (Identity.equivFin (raw choice piece line.1)) = z piece line
    rw [← named, assembleMoleculeConfiguration_nonroot_apply, read]

private def forestBoundary :
    ((source choice).pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention :=
  fun link => boundary (((forest (normalizedSections parameters) choice).linkEquivOfRealizes
    ((source choice).pieces (equation588FirstPositiveLayer ell)).1
    (forest_realizes (normalizedSections parameters) choice)).symm link)

private def actualInput : Configuration d (whole choice).incidence.lineCount → ℝ :=
  sourcePieceLiteralForestBirthInput (structural choice)
    (forest (normalizedSections parameters) choice) (forest_realizes (normalizedSections parameters) choice)
    Identity.equivFin tau epsilon fA (forestBoundary choice boundary)

private theorem history_integral_readback
    (coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) ≃ᵐ
      MoleculeNonrootConfiguration d (whole choice))
    (owners : ∀ z piece (line : NonrootLine ((source choice).pieces piece).1.data.layers),
      ∃ target : NonrootLine (whole choice).layers,
        target.1 = raw choice piece line.1 ∧ coordinates z target = z piece line)
    (root : LabelConfiguration d H) :
    (∫⁻ history : History choice full positiveH hd positive tau fA boundary ell.1 le_rfl,
      ENNReal.ofReal (geometricHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl
        (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) root, history))) =
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        ENNReal.ofReal (associatedIntegralEpsilonFactor d ((source choice).pieces piece).1.data epsilon)) *
      ∫⁻ z : ∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece,
        ENNReal.ofReal (operatorProduct (structural choice)
          (section5FullSourcePieceDeletion (structural choice) full)
          Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
          (actualInput choice (epsilon := epsilon) tau fA boundary)
          (assembleMoleculeConfiguration Identity.equivFin (literalRootChart choice root, coordinates z))) := by
  let rootRead := Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) root
  let kernel := geometricHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl
  let integrand := fun z : ∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece =>
    ENNReal.ofReal (operatorProduct (structural choice)
      (section5FullSourcePieceDeletion (structural choice) full)
      Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
      (actualInput choice (epsilon := epsilon) tau fA boundary)
      (assembleMoleculeConfiguration Identity.equivFin (literalRootChart choice root, coordinates z)))
  let factor := ∏ piece : PositiveCumulantLayerIndex ell.1,
    associatedIntegralEpsilonFactor d ((source choice).pieces piece).1.data epsilon
  have factorNonnegative : 0 ≤ factor :=
    Finset.prod_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos positive).le)
  have reindex := (piecesToHistory_preserving choice full positiveH hd positive tau fA boundary).lintegral_comp_emb
    (piecesToHistory choice full positiveH hd positive tau fA boundary).measurableEmbedding
    (fun history => ENNReal.ofReal (kernel (rootRead, history)))
  have pointwise (z : ∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) :
      ENNReal.ofReal (kernel (rootRead, piecesToHistory choice full positiveH hd positive tau fA boundary z)) =
        ENNReal.ofReal factor * integrand z := by
    have read := fullSource_geometricHistory_eq_operatorProduct choice full positiveH hd positive tau fA boundary
      (assembleMoleculeConfiguration Identity.equivFin (literalRootChart choice root, coordinates z))
    rw [coordinates_read choice full positiveH hd positive tau fA boundary coordinates owners root z] at read
    change kernel (rootRead, piecesToHistory choice full positiveH hd positive tau fA boundary z) = _ at read
    rw [read, ENNReal.ofReal_mul factorNonnegative]
    rfl
  change (∫⁻ history, ENNReal.ofReal (kernel (rootRead, history))) = _
  rw [← reindex]
  simp_rw [pointwise]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos positive).le)

/-- The existing whole geometric Q integral, evaluated on the actual
original terminal labels and the original literal initial forest. -/
def fullSourceWholeGeometricMajorant (root : LabelConfiguration d H) : ℝ≥0∞ :=
  geometricUnsignedIntegral (section5FullSourceWholeDeletion (structural choice) full)
    Identity.equivFin (by exact le_rfl) hd positive tau fA
    (fun link => forestBoundary choice boundary
      (Section15StructuralEngine.equation588CandidateRawLinkEquivFirstPieceLink (structural choice) link))
    (literalRootChart choice root)

private theorem ae_geometricHistory_whole_majorant :
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      (∫⁻ history : History choice full positiveH hd positive tau fA boundary ell.1 le_rfl,
        ENNReal.ofReal (geometricHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl
          (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) root, history))) ≤
        fullSourceWholeGeometricMajorant choice full hd positive tau fA boundary root := by
  obtain ⟨coordinates, owners, _preserving, _factor, majorant⟩ :=
    geometricSourcePiece_literalForest_positive_majorant (structural choice) full
      Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
  filter_upwards [(literalRoot_preserving (d := d) choice).quasiMeasurePreserving.ae majorant] with root good
  rw [history_integral_readback choice full positiveH hd positive tau fA boundary coordinates owners root]
  exact good (forest (normalizedSections parameters) choice) (forest_realizes (normalizedSections parameters) choice)
    fA (forestBoundary choice boundary)

/-- The original weighted PAPER source is bounded at its original literal
roots by the SAME whole geometric Q. Its section integrability is derived
from the original input L1 assumptions. The full joint history is read into
the existing operator product before any geometric integral comparison. -/
theorem ae_fullSourcePaperHistory_whole_majorant
    (small : epsilon ≤ 1)
    (capPositive : ∀ piece : PositiveCumulantLayerIndex ell.1, 1 ≤ parameters.Lambda piece.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (initialL1 : Integrable (fA 0))
    (factorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 → Integrable (fA ((n : ℝ≥0) * tau.1))) :
    let read := Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) (d := d)
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      Integrable (fun history : History choice full positiveH hd positive tau fA boundary ell.1 le_rfl =>
        paperHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl (read root, history)) ∧
      ENNReal.ofReal (paperNestedWeight choice full positiveH hd positive tau fA boundary ell.1 le_rfl (read root)) ≤
        fullSourceWholeGeometricMajorant choice full hd positive tau fA boundary root := by
  have paper := ae_fullSourcePaperHistory_geometric_integral_majorant choice full positiveH hd positive tau fA boundary
    small capPositive f0 finite initialL1 factorL1
  have geometric := ae_geometricHistory_whole_majorant choice full positiveH hd positive tau fA boundary
  filter_upwards [paper, geometric] with root paperBound geometricBound
  exact ⟨paperBound.1, paperBound.2.trans geometricBound⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullSourceGeometricHistoryIntegral


namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullSourceGeometricHistoryIntegral

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Section5FullSourcePaperHistory Section5FullSourcePaperHistoryGeometricReadback
open Section5FullSourceGeometricHistoryProduct
open scoped NNReal

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (choice : SourceChoice (normalizedSections parameters) ell.1 H)
  (full : ∀ piece, ((source choice).pieces piece).1.data.IsFull)
  (positiveH : ∀ label ∈ H, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (normalizedSections parameters) choice).Edge → InitialLinkBoundaryConvention)

/-- The already constructed volume chart from the original prefix pieces
into its SAME recursive PAPER history, for the exceptional terminal consumer. -/
def fullSourcePiecesToHistory :
    (∀ piece : PositiveCumulantLayerIndex ell.1,
      MoleculeNonrootConfiguration d ((source choice).pieces piece).1.data) ≃ᵐ
      History choice full positiveH hd positive tau fA boundary ell.1 le_rfl :=
  piecesToHistory choice full positiveH hd positive tau fA boundary

/-- The original piece-to-history chart preserves the original volumes. -/
theorem measurePreserving_fullSourcePiecesToHistory :
    MeasurePreserving (fullSourcePiecesToHistory choice full positiveH hd positive tau fA boundary)
      (volume : Measure (∀ piece : PositiveCumulantLayerIndex ell.1,
        MoleculeNonrootConfiguration d ((source choice).pieces piece).1.data))
      (volume : Measure (History choice full positiveH hd positive tau fA boundary ell.1 le_rfl)) :=
  piecesToHistory_preserving choice full positiveH hd positive tau fA boundary

/-- The original nonroot owner coordinates read back the same recursive
history; this is the prefix interface needed by the appended error source. -/
theorem fullSourcePiecesToHistory_read
    (z : Configuration d (whole choice).incidence.lineCount) :
    (fullSourceHistoryCoordinates choice full positiveH hd positive tau fA boundary z).2 =
      fullSourcePiecesToHistory choice full positiveH hd positive tau fA boundary
        (fun piece line => z (raw choice piece line.1).val) := by
  change (fullSourcePrefixHistoryCoordinates choice full positiveH hd positive tau fA boundary ell.1 le_rfl z).2 = _
  rw [historyChart_read]
  rfl

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullSourceGeometricHistoryIntegral
