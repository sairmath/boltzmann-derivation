module

public import Boltzmann.HardSphere.Section5MarkedPaperStepHistory
public import Boltzmann.HardSphere.Section5LiteralInitialForestIntegrable
public import Boltzmann.HardSphere.Section5FullSourceDeletion
public import Boltzmann.HardSphere.Section5FullBoundedMarkedSupport
public import Boltzmann.HardSphere.Equation587OriginalRecursiveRealization
public import Boltzmann.HardSphere.Definition514MarkedNormalizedOrbitAverage

/-!
# The genuine paper history of each original full regular source

Choose the existing Q-normalized representative of each original quotient.
Starting with positive literal terminal labels, every previous-label subset
in the original recursive source tree is positive. This derives the finite
ambient bounds needed by the native PAPER history theorem, rather than
assuming a bound for arbitrary labeled representatives.

For each actual full SourceChoice, use its own constructed piece deletions.
The complete native PAPER kernel retains all lower nonroot coordinates and
the literal initial forest. Input L1 produces joint history L1 by induction,
and the original nested native integrals equal the joint history integral
at almost every literal root. This is not the unweighted geometric
fullSourceWeight. Comparison with the structural geometric operator product
and its whole-molecule positive majorant remains a separate readback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullSourcePaperHistory
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalRecursiveRealization Section5GeometricCSourceWeight
open Section15StructuralEngine
open scoped NNReal BigOperators
noncomputable section

private def unmarked {caps : Definition57Parameters} {layer : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot caps layer Q) : Definition514MarkedExactFAtRoot caps layer Q :=
  ⟨M, ∅, Finset.empty_subset _⟩

private def normalizedSection (caps : Definition57Parameters) (layer : ℕ) (Q : Finset ℕ) :
    RepresentativeSection caps layer Q where
  choose cls := definition514QNormalizedExactFAtRoot (unmarked (Quotient.out cls))
  class_choose cls := by
    have same := (definition511FAtRootClass_eq_iff caps layer Q
      (definition514QNormalizedExactFAtRoot (unmarked (Quotient.out cls))) (Quotient.out cls)).mpr
        ⟨(definition514QNormalizationMarkedIso (unmarked (Quotient.out cls))).moleculeIso.symm⟩
    exact same.trans (Quotient.out_eq cls)

/-- A section of the ORIGINAL regular quotients using the already proved
Q-normalization. Literal root labels and every quotient class are retained. -/
def normalizedSections (parameters : Proposition325Parameters) : Sections parameters :=
  fun layer Q => normalizedSection (layerCaps parameters layer) layer Q

private theorem selected_labels_positive {parameters : Proposition325Parameters}
    (layer : ℕ) (Q : Finset ℕ) (positiveQ : ∀ label ∈ Q, 1 ≤ label)
    (cls : Definition511FAtRoot (layerCaps parameters layer) layer Q)
    (label : ℕ) (member : label ∈ ((normalizedSections parameters layer Q).choose cls).1.labels.labelSet) :
    1 ≤ label := by
  change label ∈ (definition514QNormalizedLabeledMolecule (unmarked (Quotient.out cls))).labels.labelSet at member
  rw [definition514QNormalizedLabeledMolecule_labelSet] at member
  rcases Finset.mem_union.mp member with root | nonroot
  · exact positiveQ label root
  · have lower := (Finset.mem_Icc.mp nonroot).1
    omega

private theorem tree_piece_positive {parameters : Proposition325Parameters} :
    ∀ {layer : ℕ} {Q : Finset ℕ} (tree : Tree (normalizedSections parameters) layer Q)
      (_positiveQ : ∀ label ∈ Q, 1 ≤ label)
      (piece : PositiveCumulantLayerIndex layer)
      (line : (pieceAt (normalizedSections parameters) tree piece).data.incidence.Line),
      1 ≤ (pieceAt (normalizedSections parameters) tree piece).labels line
  | 0, _, _, _, piece, _ => False.elim (by have bounds := Finset.mem_Icc.mp piece.2; omega)
  | layer + 1, Q, tree, positiveQ, piece, line => by
      revert line
      let selector := normalizedSections parameters (layer + 1) Q
      let previous := (choiceLiteralEquiv selector tree.1).2
      have previousPositive : ∀ label ∈ previous.1, 1 ≤ label := by
        intro label member
        exact selected_labels_positive (layer + 1) Q positiveQ tree.1.1 label (previous.2.1 member)
      by_cases lower : piece.1 ≤ layer
      · have same : pieceAt (normalizedSections parameters) tree piece =
            pieceAt (normalizedSections parameters) tree.2
              ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩ := by
          rw [pieceAt, dite_eq_left lower]
        apply (congrArg (fun M : LabeledMolecule =>
          ∀ line : M.data.incidence.Line, 1 ≤ M.labels line) same).mpr
        exact tree_piece_positive tree.2 previousPositive
          ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, lower⟩⟩
      · have same : pieceAt (normalizedSections parameters) tree piece =
            (selector.choose tree.1.1).1 := by
          rw [pieceAt, dite_eq_right lower]
        apply (congrArg (fun M : LabeledMolecule =>
          ∀ line : M.data.incidence.Line, 1 ≤ M.labels line) same).mpr
        intro line
        exact selected_labels_positive (layer + 1) Q positiveQ tree.1.1 _
          (((selector.choose tree.1.1).1.labels.mem_labelSet _).mpr ⟨line, rfl⟩)

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (choice : SourceChoice (normalizedSections parameters) ell.1 H)

private abbrev source := sequence (normalizedSections parameters) choice
private abbrev structural := Section15StructuralSequence.ofRegular (source choice)

private def rootIndex (n : ℕ) (bounded : n ≤ ell.1) : CumulantLayerIndex ell.1 :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩

private def nextPiece (n : ℕ) (bounded : n + 1 ≤ ell.1) : PositiveCumulantLayerIndex ell.1 :=
  ⟨n + 1, Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le n), bounded⟩⟩

private abbrev marked (piece : PositiveCumulantLayerIndex ell.1) := equation587PieceMarked (source choice) piece

private def ambient (piece : PositiveCumulantLayerIndex ell.1) : ℕ :=
  ((source choice).pieces piece).1.labels.labelSet.sup id

private theorem pieceBounds (positiveH : ∀ label ∈ H, 1 ≤ label)
    (piece : PositiveCumulantLayerIndex ell.1) (line : ((source choice).pieces piece).1.data.incidence.Line) :
    ((source choice).pieces piece).1.labels line ∈ Finset.Icc 1 (ambient choice piece) := by
  refine Finset.mem_Icc.mpr ⟨tree_piece_positive choice.1 positiveH piece line, ?_⟩
  exact Finset.le_sup (f := id) ((((source choice).pieces piece).1.labels.mem_labelSet _).mpr ⟨line, rfl⟩)

private def History (d : ℕ) : (n : ℕ) → (bounded : n ≤ ell.1) → Type
  | 0, _ => PUnit.{1}
  | n + 1, bounded =>
      MoleculeNonrootConfiguration d ((source choice).pieces (nextPiece n bounded)).1.data ×
        History d n ((Nat.le_succ n).trans bounded)

private instance historyMeasure (d : ℕ) : (n : ℕ) → (bounded : n ≤ ell.1) →
    MeasureSpace (History choice d n bounded)
  | 0, _ => inferInstanceAs (MeasureSpace PUnit.{1})
  | n + 1, bounded => by
      letI := historyMeasure d n ((Nat.le_succ n).trans bounded)
      exact Measure.prod.measureSpace

private instance historySigmaFinite (d : ℕ) : (n : ℕ) → (bounded : n ≤ ell.1) →
    SigmaFinite (volume : Measure (History choice d n bounded))
  | 0, _ => by
      change SigmaFinite (Measure.dirac (PUnit.unit : PUnit.{1}))
      exact Measure.dirac.instSigmaFinite
  | n + 1, bounded => by
      haveI := historySigmaFinite d n ((Nat.le_succ n).trans bounded)
      haveI : SigmaFinite (volume : Measure
          (MoleculeNonrootConfiguration d ((source choice).pieces (nextPiece n bounded)).1.data)) :=
        Measure.pi.sigmaFinite _
      change SigmaFinite ((volume : Measure
        (MoleculeNonrootConfiguration d ((source choice).pieces (nextPiece n bounded)).1.data)).prod
        (volume : Measure (History choice d n ((Nat.le_succ n).trans bounded))))
      infer_instance

variable (full : ∀ piece, ((source choice).pieces piece).1.data.IsFull)
  (positiveH : ∀ label ∈ H, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (normalizedSections parameters) choice).Edge → InitialLinkBoundaryConvention)

/-- The genuine weighted history kernel of this original full source.
Every step uses its own complete PAPER weight and constructed deletion;
all preceding nonroot coordinates remain explicit. Birth factors are the
absolute original fA at their actual layer times. -/
def paperHistoryKernel : (n : ℕ) → (bounded : n ≤ ell.1) →
    LabelConfiguration d ((source choice).roots (rootIndex n bounded)) × History choice d n bounded → ℝ
  | 0, _ => fun input => initialForestInput (forest (normalizedSections parameters) choice) epsilon fA boundary input.1
  | n + 1, bounded => fun input =>
      markedPaperStepKernel (marked choice (nextPiece n bounded))
        (section5FullSourcePieceDeletion (structural choice) full (nextPiece n bounded))
        (pieceBounds choice positiveH (nextPiece n bounded)) hd positive tau
        (fun point => |fA ((n : ℝ≥0) * tau.1) point|)
        (fun previous => paperHistoryKernel n ((Nat.le_succ n).trans bounded) (previous, input.2.2))
        input.1 input.2.1

/-- The corresponding original ordered native PAPER integrals. This
definition keeps the full preceding function as the next marked prior;
it makes no identification with the geometric fullSourceWeight. -/
def paperNestedWeight : (n : ℕ) → (bounded : n ≤ ell.1) →
    LabelConfiguration d ((source choice).roots (rootIndex n bounded)) → ℝ
  | 0, _ => initialForestInput (forest (normalizedSections parameters) choice) epsilon fA boundary
  | n + 1, bounded => fun root =>
      ∫ nonroot, markedPaperStepKernel (marked choice (nextPiece n bounded))
        (section5FullSourcePieceDeletion (structural choice) full (nextPiece n bounded))
        (pieceBounds choice positiveH (nextPiece n bounded)) hd positive tau
        (fun point => |fA ((n : ℝ≥0) * tau.1) point|)
        (paperNestedWeight n ((Nat.le_succ n).trans bounded)) root nonroot

variable (small : epsilon ≤ 1)
  (capPositive : ∀ piece : PositiveCumulantLayerIndex ell.1, 1 ≤ parameters.Lambda piece.1)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (factorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 → Integrable (fA ((n : ℝ≥0) * tau.1)))

include small capPositive f0 finite initialL1 factorL1

private theorem joint_L1 (n : ℕ) (bounded : n ≤ ell.1) :
    Integrable (paperHistoryKernel choice full positiveH hd positive tau fA boundary n bounded) := by
  induction n with
  | zero =>
      haveI : IsProbabilityMeasure (volume : Measure PUnit.{1}) := by
        change IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit.{1}))
        infer_instance
      exact (initialForestInput_integrable (forest (normalizedSections parameters) choice)
        positive small fA initialL1 boundary).comp_fst (volume : Measure PUnit.{1})
  | succ n ih =>
      exact integrable_markedPaperStepHistoryKernel (marked choice (nextPiece n bounded))
        (section5FullSourcePieceDeletion (structural choice) full (nextPiece n bounded))
        (pieceBounds choice positiveH (nextPiece n bounded)) hd positive tau
        (capPositive (nextPiece n bounded)) f0 finite
        (fun point => |fA ((n : ℝ≥0) * tau.1) point|) (factorL1 n bounded).abs
        (paperHistoryKernel choice full positiveH hd positive tau fA boundary n ((Nat.le_succ n).trans bounded))
        (ih ((Nat.le_succ n).trans bounded))

/-- Every prefix of the SAME original full source has genuine joint L1
and its nested native PAPER integral equals its full history integral at
almost every literal root. Both facts are derived from original input L1,
including the literal initial forest; neither is an output hypothesis.

At the full regular prefix this supplies the prior for the existing
FullErrorMarkedHistory consumer, for every terminal previous-label subset.
The exceptional terminal is not inserted or recast as regular here. -/
private theorem paperHistory_L1_and_ae_nestedIntegral (n : ℕ) (bounded : n ≤ ell.1) :
    Integrable (paperHistoryKernel choice full positiveH hd positive tau fA boundary n bounded) ∧
      ∀ᵐ root : LabelConfiguration d ((source choice).roots (rootIndex n bounded)) ∂volume,
        paperNestedWeight choice full positiveH hd positive tau fA boundary n bounded root =
          ∫ history : History choice d n bounded,
            paperHistoryKernel choice full positiveH hd positive tau fA boundary n bounded (root, history) := by
  refine ⟨joint_L1 choice full positiveH hd positive tau fA boundary small capPositive f0 finite initialL1 factorL1 n bounded, ?_⟩
  induction n with
  | zero =>
      haveI : IsProbabilityMeasure (volume : Measure PUnit.{1}) := by
        change IsProbabilityMeasure (Measure.dirac (PUnit.unit : PUnit.{1}))
        infer_instance
      filter_upwards [] with root
      change initialForestInput (forest (normalizedSections parameters) choice) epsilon fA boundary root =
        ∫ _history : PUnit.{1}, initialForestInput (forest (normalizedSections parameters) choice) epsilon fA boundary root
      simp
  | succ n ih =>
      let previousBound := (Nat.le_succ n).trans bounded
      let prior := paperHistoryKernel choice full positiveH hd positive tau fA boundary n previousBound
      have priorL1 := joint_L1 choice full positiveH hd positive tau fA boundary small capPositive f0 finite initialL1 factorL1 n previousBound
      have previousEq := ih previousBound
      have congruent := ae_markedPaperStep_prior_congr (marked choice (nextPiece n bounded))
        (section5FullSourcePieceDeletion (structural choice) full (nextPiece n bounded))
        (pieceBounds choice positiveH (nextPiece n bounded)) hd positive tau
        (paperNestedWeight choice full positiveH hd positive tau fA boundary n previousBound)
        (fun previous => ∫ history : History choice d n previousBound, prior (previous, history)) previousEq
      have interchange := ae_markedPaperStep_historyIntegral (marked choice (nextPiece n bounded))
        (section5FullSourcePieceDeletion (structural choice) full (nextPiece n bounded))
        (pieceBounds choice positiveH (nextPiece n bounded)) hd positive tau
        (capPositive (nextPiece n bounded)) f0 finite
        (fun point => |fA ((n : ℝ≥0) * tau.1) point|) (factorL1 n bounded).abs prior priorL1
      filter_upwards [congruent, interchange] with root same integrate
      exact (same (fun point => |fA ((n : ℝ≥0) * tau.1) point|)).trans integrate.2

omit small capPositive f0 finite initialL1 factorL1 in
private theorem terminal_preserving :
    MeasurePreserving (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) (d := d)) := by
  let names : {label : ℕ // label ∈ (source choice).roots (equation587TerminalRootIndex ell)} ≃
      {label : ℕ // label ∈ H} :=
    Equiv.subtypeEquivRight (fun _ => by rw [(source choice).terminalRoot_eq])
  let chart := MeasurableEquiv.piCongrLeft
    (fun _ : {label : ℕ // label ∈ (source choice).roots (equation587TerminalRootIndex ell)} => PhasePoint d) names.symm
  have read : (fun root => chart root) =
      Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) (d := d) := by
    funext root label
    have coordinate := MeasurableEquiv.piCongrLeft_apply_apply names.symm
      (β := fun _ : {label : ℕ // label ∈ (source choice).roots (equation587TerminalRootIndex ell)} => PhasePoint d)
      root (names label)
    rw [Equiv.symm_apply_apply] at coordinate
    exact coordinate
  rw [← read]
  exact volume_measurePreserving_piCongrLeft
    (fun _ : {label : ℕ // label ∈ (source choice).roots (equation587TerminalRootIndex ell)} => PhasePoint d)
    names.symm

/-- The full native PAPER history is a genuine L1 prior on the SAME
literal terminal H and all original lower nonroot coordinates. Its history
integral reads the original ordered native recursion at H almost everywhere.
For an exceptional layer ell ≥ 2, instantiate this at its actual regular
prefix ell - 1; the separate first-layer error is not folded into this
regular-prefix statement. No terminal previous subset is excluded. -/
theorem fullSourcePaperHistory_L1_and_ae_nestedIntegral :
    let read := Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) (d := d)
    let prior := fun input : LabelConfiguration d H × History choice d ell.1 le_rfl =>
      paperHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl (read input.1, input.2)
    Integrable prior ∧
      ∀ᵐ root : LabelConfiguration d H ∂volume,
        paperNestedWeight choice full positiveH hd positive tau fA boundary ell.1 le_rfl (read root) =
          ∫ history : History choice d ell.1 le_rfl, prior (root, history) := by
  dsimp only
  have prefixLaw := paperHistory_L1_and_ae_nestedIntegral choice full positiveH hd positive tau fA boundary
    small capPositive f0 finite initialL1 factorL1 ell.1 le_rfl
  have preserving := terminal_preserving choice (d := d)
  have jointPreserving := preserving.prod (MeasurePreserving.id (volume : Measure (History choice d ell.1 le_rfl)))
  exact ⟨jointPreserving.integrable_comp_of_integrable prefixLaw.1, preserving.quasiMeasurePreserving.ae prefixLaw.2⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullSourcePaperHistory
