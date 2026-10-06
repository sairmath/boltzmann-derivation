module

public import Boltzmann.HardSphere.Section5FullSourcePaperHistory

/-!
# The last native PAPER integral of the same joined source

Joining one original normalized Choice to an original lower SourceChoice
only adds the last node of its existing tree. At every lower index the
selected molecule, literal roots and initial forest are the same. Read the
native PAPER recursion across these dependent carriers, preserving its
canonical complete deletion, every epsilon factor and the supplied forest
boundary convention. No geometric replacement of the PAPER weight is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullSourcePaperRecursion
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalRecursiveRealization Section5FullSourcePaperHistory
open Section15StructuralEngine
open scoped NNReal
noncomputable section

private theorem realizes_cons {parameters : Proposition325Parameters}
    (selectors : Sections parameters) {n : ℕ} {Q : Finset ℕ} (positive : 1 ≤ n)
    (upper : Choice (selectors (n + 1) Q))
    (lower : Tree selectors n (choiceLiteralEquiv (selectors (n + 1) Q) upper).2.1)
    (realizes : RealizesFirst selectors lower) :
    RealizesFirst selectors (show Tree selectors (n + 1) Q from ⟨upper, lower⟩) := by
  cases n with
  | zero => omega
  | succ n => exact realizes

variable {parameters : Proposition325Parameters}
  {layer : PositiveCumulantLayerIndex parameters.L} {Q : Finset ℕ}

/-- The actual marking of the upper original normalized Choice. -/
def normalizedSourceChoiceMarked
    (upper : Choice (normalizedSections parameters (layer.1 + 1) Q)) :
    Definition514MarkedExactFAtRoot (layerCaps parameters (layer.1 + 1)) (layer.1 + 1) Q where
  molecule := (normalizedSections parameters (layer.1 + 1) Q).choose upper.1
  previousLabels := (choiceLiteralEquiv (normalizedSections parameters (layer.1 + 1) Q) upper).2.1
  previousLabels_subset := (choiceLiteralEquiv (normalizedSections parameters (layer.1 + 1) Q) upper).2.2.1

variable (upper : Choice (normalizedSections parameters (layer.1 + 1) Q))
  (lower : SourceChoice (normalizedSections parameters) layer.1
    (normalizedSourceChoiceMarked (layer := layer) upper).previousLabels)

/-- Add the upper Choice to the SAME original lower tree. The bottom
forest realization is inherited because the lower layer is positive. -/
def joinNormalizedSourceChoice : SourceChoice (normalizedSections parameters) (layer.1 + 1) Q :=
  ⟨⟨upper, lower.1⟩, realizes_cons (normalizedSections parameters)
    (Finset.mem_Icc.mp layer.2).1 upper lower.1 lower.2⟩

variable (nextBound : layer.1 + 1 ≤ parameters.L)

private def nextLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨layer.1 + 1, Finset.mem_Icc.mpr ⟨by omega, nextBound⟩⟩
private abbrev joinedSequence := sequence (normalizedSections parameters)
  (ell := nextLayer (layer := layer) nextBound) (joinNormalizedSourceChoice (layer := layer) upper lower)
private abbrev lowerSequence := sequence (normalizedSections parameters) (ell := layer) lower

private def rootIndex {L : ℕ} (n : ℕ) (bounded : n ≤ L) : CumulantLayerIndex L :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩
private def nextPiece {L : ℕ} (n : ℕ) (bounded : n + 1 ≤ L) : PositiveCumulantLayerIndex L :=
  ⟨n + 1, Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le n), bounded⟩⟩

private theorem roots_lower (n : ℕ) (bounded : n ≤ layer.1) :
    (joinedSequence (layer := layer) upper lower nextBound).roots (rootIndex n (bounded.trans (Nat.le_succ _))) =
      (lowerSequence (layer := layer) upper lower).roots (rootIndex n bounded) := by
  change (if h : n ≤ layer.1 then rootsAt (normalizedSections parameters) lower.1 _ else Q) = _
  exact dite_eq_left bounded

private theorem piece_lower (n : ℕ) (bounded : n + 1 ≤ layer.1) :
    ((joinedSequence (layer := layer) upper lower nextBound).pieces
      (nextPiece n (bounded.trans (Nat.le_succ _)))).1 =
      ((lowerSequence (layer := layer) upper lower).pieces (nextPiece n bounded)).1 := by
  change (if h : n + 1 ≤ layer.1 then pieceAt (normalizedSections parameters) lower.1 _ else _) = _
  exact dite_eq_left bounded

private theorem piece_top :
    ((joinedSequence (layer := layer) upper lower nextBound).pieces (nextPiece layer.1 le_rfl)).1 =
      (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1 := by
  change (if h : layer.1 + 1 ≤ layer.1 then _ else _) = _
  exact dite_eq_right (by omega)

/-- Fullness of this joined source comes precisely from the actual upper
piece and the supplied full lower source, with every old piece retained. -/
theorem joinNormalizedSourceChoice_full
    (upperFull : (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.data.IsFull)
    (lowerFull : ∀ piece, ((lowerSequence (layer := layer) upper lower).pieces piece).1.data.IsFull) :
    ∀ piece, ((joinedSequence (layer := layer) upper lower nextBound).pieces piece).1.data.IsFull := by
  intro piece
  change (pieceAt (normalizedSections parameters) (show Tree (normalizedSections parameters)
    (layer.1 + 1) Q from ⟨upper, lower.1⟩) piece).data.IsFull
  by_cases bounded : piece.1 ≤ layer.1
  · simp only [pieceAt, dite_eq_left bounded]
    exact lowerFull ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, bounded⟩⟩
  · simp only [pieceAt, dite_eq_right bounded]
    exact upperFull

private theorem marked_heq {caps : Definition57Parameters} {n : ℕ} {firstQ secondQ : Finset ℕ}
    (first : Definition514MarkedExactFAtRoot caps n firstQ)
    (second : Definition514MarkedExactFAtRoot caps n secondQ)
    (roots : firstQ = secondQ) (molecule : first.molecule.1 = second.molecule.1)
    (previous : first.previousLabels = second.previousLabels) : HEq first second := by
  cases roots
  rcases first with ⟨⟨firstM, firstGood⟩, firstH, firstIncluded⟩
  rcases second with ⟨⟨secondM, secondGood⟩, secondH, secondIncluded⟩
  dsimp only at molecule previous
  cases molecule
  cases previous
  rfl

private theorem deletion_heq (first second : LabeledMolecule) (same : first = second)
    (firstFull : first.data.IsFull) (secondFull : second.data.IsFull) :
    HEq (Classical.choice (allODeletedCMolecule_nonempty_of_isFull _ first.wellFormed firstFull))
      (Classical.choice (allODeletedCMolecule_nonempty_of_isFull _ second.wellFormed secondFull)) := by
  cases same
  rfl

private theorem integralStep_heq {d : ℕ} {caps : Definition57Parameters} {n firstN secondN : ℕ}
    {firstQ secondQ : Finset ℕ}
    {first : Definition514MarkedExactFAtRoot caps n firstQ}
    {second : Definition514MarkedExactFAtRoot caps n secondQ}
    {firstDeleted : AllODeletedCMolecule first.molecule.1.data}
    {secondDeleted : AllODeletedCMolecule second.molecule.1.data}
    {firstBounds : ∀ line, first.molecule.1.labels line ∈ Finset.Icc 1 firstN}
    {secondBounds : ∀ line, second.molecule.1.labels line ∈ Finset.Icc 1 secondN}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (factor : PhasePoint d → ℝ)
    {firstPrior : Definition514MarkedLabelConfiguration d first → ℝ}
    {secondPrior : Definition514MarkedLabelConfiguration d second → ℝ}
    (roots : firstQ = secondQ) (ambient : firstN = secondN)
    (marked : HEq first second) (deleted : HEq firstDeleted secondDeleted)
    (prior : HEq firstPrior secondPrior) :
    HEq (fun root : LabelConfiguration d firstQ =>
      ∫ nonroot, markedPaperStepKernel first firstDeleted firstBounds hd positive tau factor firstPrior root nonroot)
      (fun root : LabelConfiguration d secondQ =>
      ∫ nonroot, markedPaperStepKernel second secondDeleted secondBounds hd positive tau factor secondPrior root nonroot) := by
  cases roots
  cases ambient
  cases eq_of_heq marked
  cases eq_of_heq deleted
  cases eq_of_heq prior
  rfl

private theorem terminal_prior_heq {d : ℕ} {first second : Finset ℕ}
    (same : first = second) (value : LabelConfiguration d first → ℝ) :
    HEq value (fun root : LabelConfiguration d second =>
      value (fun label => root ⟨label.1, same ▸ label.2⟩)) := by
  cases same
  rfl

private theorem terminal_apply {d : ℕ} {first second : Finset ℕ}
    (same : first = second) (firstValue : LabelConfiguration d first → ℝ)
    (secondValue : LabelConfiguration d second → ℝ) (equal : HEq firstValue secondValue)
    (root : LabelConfiguration d second) :
    firstValue (fun label => root ⟨label.1, same ▸ label.2⟩) = secondValue root := by
  cases same
  exact congrFun (eq_of_heq equal) root

variable (upperFull : (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.data.IsFull)
  (lowerFull : ∀ piece, ((lowerSequence (layer := layer) upper lower).pieces piece).1.data.IsFull)
  (positiveQ : ∀ label ∈ Q, 1 ≤ label)
  (positivePrevious : ∀ label ∈ (normalizedSourceChoiceMarked (layer := layer) upper).previousLabels, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (leaf : Equation571InitialForestSummand H0),
    leaf.Edge → InitialLinkBoundaryConvention)

private theorem nested_lower (n : ℕ) (bounded : n ≤ layer.1) :
    HEq (paperNestedWeight (ell := nextLayer (layer := layer) nextBound) (joinNormalizedSourceChoice (layer := layer) upper lower)
      (joinNormalizedSourceChoice_full (layer := layer) upper lower nextBound upperFull lowerFull)
      positiveQ hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) (ell := nextLayer (layer := layer) nextBound) (joinNormalizedSourceChoice (layer := layer) upper lower)))
      n (bounded.trans (Nat.le_succ _)))
      (paperNestedWeight (ell := layer) lower lowerFull positivePrevious hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) (ell := layer) lower)) n bounded) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have previousBound : n ≤ layer.1 := (Nat.le_succ n).trans bounded
      have molecule := piece_lower (layer := layer) upper lower nextBound n bounded
      have current := roots_lower (layer := layer) upper lower nextBound (n + 1) bounded
      have previous := roots_lower (layer := layer) upper lower nextBound n previousBound
      have marks := marked_heq
        (equation587PieceMarked (joinedSequence (layer := layer) upper lower nextBound)
          (nextPiece n (bounded.trans (Nat.le_succ _))))
        (equation587PieceMarked (lowerSequence (layer := layer) upper lower) (nextPiece n bounded))
        current molecule previous
      simp only [paperNestedWeight]
      exact integralStep_heq hd positive tau _ current
        (congrArg (fun M : LabeledMolecule => M.labels.labelSet.sup id) molecule)
        marks (deletion_heq _ _ molecule
          (joinNormalizedSourceChoice_full (layer := layer) upper lower nextBound upperFull lowerFull
            (nextPiece n (bounded.trans (Nat.le_succ _))))
          (lowerFull (nextPiece n bounded))) (ih previousBound)

/-- The original joined source's final PAPER integral is the actual
upper marked step with its SAME complete lower PAPER value as prior.
Only literal label witnesses change; this is pointwise and assumes no
integrability or equality with an unweighted source function. -/
theorem joinedSource_paperNestedWeight_succ
    (bounds : ∀ line, (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.labels line ∈
      Finset.Icc 1 ((normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.labels.labelSet.sup id))
    (root : LabelConfiguration d Q) :
    paperNestedWeight (ell := nextLayer (layer := layer) nextBound) (joinNormalizedSourceChoice (layer := layer) upper lower)
      (joinNormalizedSourceChoice_full (layer := layer) upper lower nextBound upperFull lowerFull)
      positiveQ hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) (ell := nextLayer (layer := layer) nextBound) (joinNormalizedSourceChoice (layer := layer) upper lower)))
      (layer.1 + 1) le_rfl
      (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration
        (joinedSequence (layer := layer) upper lower nextBound) root) =
    ∫ nonroot : MoleculeNonrootConfiguration d (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.data,
      markedPaperStepKernel (normalizedSourceChoiceMarked (layer := layer) upper)
        (Classical.choice (allODeletedCMolecule_nonempty_of_isFull _
          (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.wellFormed upperFull))
        bounds hd positive tau (fun point => |fA ((layer.1 : ℝ≥0) * tau.1) point|)
        (fun previous => paperNestedWeight (ell := layer) lower lowerFull positivePrevious hd positive tau fA
          (boundaries _ (forest (normalizedSections parameters) (ell := layer) lower)) layer.1 le_rfl
          (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (lowerSequence (layer := layer) upper lower) previous))
        root nonroot := by
  have molecule := piece_top (layer := layer) upper lower nextBound
  have current := (joinedSequence (layer := layer) upper lower nextBound).terminalRoot_eq
  have previous : (joinedSequence (layer := layer) upper lower nextBound).roots
      (rootIndex layer.1 (Nat.le_succ _)) = (normalizedSourceChoiceMarked (layer := layer) upper).previousLabels :=
    (roots_lower (layer := layer) upper lower nextBound layer.1 le_rfl).trans (lowerSequence (layer := layer) upper lower).terminalRoot_eq
  have marks := marked_heq
    (equation587PieceMarked (joinedSequence (layer := layer) upper lower nextBound) (nextPiece layer.1 le_rfl))
    (normalizedSourceChoiceMarked (layer := layer) upper) current molecule previous
  have prior := (nested_lower (layer := layer) upper lower nextBound upperFull lowerFull positiveQ positivePrevious
    hd positive tau fA boundaries layer.1 le_rfl).trans
      (terminal_prior_heq (lowerSequence (layer := layer) upper lower).terminalRoot_eq
        (paperNestedWeight (ell := layer) lower lowerFull positivePrevious hd positive tau fA
          (boundaries _ (forest (normalizedSections parameters) (ell := layer) lower)) layer.1 le_rfl))
  apply terminal_apply current _ _ ?_ root
  simp only [paperNestedWeight]
  exact integralStep_heq hd positive tau _ current
    (congrArg (fun M : LabeledMolecule => M.labels.labelSet.sup id) molecule)
    marks (deletion_heq _ _ molecule
      (joinNormalizedSourceChoice_full (layer := layer) upper lower nextBound upperFull lowerFull
        (nextPiece layer.1 le_rfl)) upperFull) prior

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullSourcePaperRecursion
