module

public import Boltzmann.HardSphere.Section5InitialGainFullSourcePaperSum
public import Boltzmann.HardSphere.Section5FullSourcePaperRecursion
public import Boltzmann.HardSphere.Section5ActualNextCoherentCumulant

/-!
# Exact successor recursion on the corrected actual source carrier

Joining an unchanged normalized upper Choice to the corrected lower source
keeps the same zero-layer forest, full prior and all original PAPER factors.
The literal head/tail bijection then flattens the finite successor row with
coefficient one. The actual next coherent cumulant is the existing one.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourcePaperRecursion
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalClassSections
open Equation587OriginalRecursiveChoices (Sections layerCaps)
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperHistory
open Section5FullSourcePaperHistory (normalizedSections)
open Section5FullSourcePaperRecursion (normalizedSourceChoiceMarked)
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
  (boundaries : ∀ H0 (leaf : Equation571InitialGainForest H0),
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
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourcePaperRecursion

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourcePaperRecurrence
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalClassSections
open Equation587OriginalRecursiveChoices (layerCaps)
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperHistory
open Section5FullSourcePaperHistory (normalizedSections)
open Section5FullSourcePaperRecursion (normalizedSourceChoiceMarked)
open Section5InitialGainFullSourcePaperSum Section5InitialGainFullSourcePaperRecursion
open scoped NNReal BigOperators
noncomputable section

section Flatten
variable {parameters : Proposition325Parameters}
  (layer : PositiveCumulantLayerIndex parameters.L)
  (nextBound : layer.1 + 1 ≤ parameters.L) (Q : Finset ℕ)

private def nextLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨layer.1 + 1, Finset.mem_Icc.mpr ⟨by omega, nextBound⟩⟩

private abbrev Upper := Choice (normalizedSections parameters (layer.1 + 1) Q)
private abbrev Full (atLayer : PositiveCumulantLayerIndex parameters.L) (roots : Finset ℕ) :=
  {source : SourceChoice (normalizedSections parameters) atLayer.1 roots //
    ∀ piece, ((sequence (normalizedSections parameters) source).pieces piece).1.data.IsFull}
private abbrev FullUpper := {upper : Upper layer Q //
  (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.data.IsFull}
private abbrev Rows := Σ upper : FullUpper layer Q,
  Full layer (normalizedSourceChoiceMarked (layer := layer) upper.1).previousLabels

private instance upperFinite : Finite (Upper layer Q) := choice_finite _
private instance upperFintype : Fintype (Upper layer Q) := Fintype.ofFinite _
private instance fullFinite (atLayer : PositiveCumulantLayerIndex parameters.L) (roots : Finset ℕ) :
    Finite (Full atLayer roots) := by
  letI := sourceChoice_finite (normalizedSections parameters) atLayer.1 roots
  infer_instance
private instance fullFintype (atLayer : PositiveCumulantLayerIndex parameters.L) (roots : Finset ℕ) :
    Fintype (Full atLayer roots) := Fintype.ofFinite _

private def head (source : Full (nextLayer layer nextBound) Q) : Upper layer Q := source.1.1.1

private theorem realizes_tail {n : ℕ} (positive : 1 ≤ n)
    (tree : Tree (normalizedSections parameters) (n + 1) Q)
    (realizes : RealizesFirst (normalizedSections parameters) tree) :
    RealizesFirst (normalizedSections parameters) tree.2 := by
  cases n with
  | zero => omega
  | succ n => exact realizes

private def tail (source : Full (nextLayer layer nextBound) Q) :
    SourceChoice (normalizedSections parameters) layer.1
      (normalizedSourceChoiceMarked (layer := layer) (head layer nextBound Q source)).previousLabels :=
  ⟨source.1.1.2, realizes_tail Q (Finset.mem_Icc.mp layer.2).1 source.1.1 source.1.2⟩

private theorem head_full (source : Full (nextLayer layer nextBound) Q) :
    (normalizedSourceChoiceMarked (layer := layer) (head layer nextBound Q source)).molecule.1.data.IsFull := by
  rcases source with ⟨⟨⟨upper, lower⟩, realizes⟩, full⟩
  have selected := full ⟨layer.1 + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  change (pieceAt (normalizedSections parameters)
    (show Tree (normalizedSections parameters) (layer.1 + 1) Q from ⟨upper, lower⟩)
    ⟨layer.1 + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩).data.IsFull at selected
  change ((normalizedSections parameters (layer.1 + 1) Q).choose upper.1).1.data.IsFull
  simpa only [pieceAt, dite_eq_right (by omega : ¬layer.1 + 1 ≤ layer.1)] using selected

private theorem tail_full (source : Full (nextLayer layer nextBound) Q) :
    ∀ piece, ((sequence (normalizedSections parameters) (tail layer nextBound Q source)).pieces piece).1.data.IsFull := by
  rcases source with ⟨⟨⟨upper, lower⟩, realizes⟩, full⟩
  intro piece
  have bounded := (Finset.mem_Icc.mp piece.2).2
  have selected := full ⟨piece.1, Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp piece.2).1, bounded.trans (Nat.le_succ _)⟩⟩
  change (pieceAt (normalizedSections parameters)
    (show Tree (normalizedSections parameters) (layer.1 + 1) Q from ⟨upper, lower⟩)
    ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, bounded.trans (Nat.le_succ _)⟩⟩).data.IsFull at selected
  change (pieceAt (normalizedSections parameters) lower piece).data.IsFull
  simpa only [pieceAt, dite_eq_left bounded] using selected

private def joinEquiv : Rows layer Q ≃ Full (nextLayer layer nextBound) Q where
  toFun row := ⟨joinNormalizedSourceChoice (layer := layer) row.1.1 row.2.1,
    joinNormalizedSourceChoice_full (layer := layer) row.1.1 row.2.1 nextBound row.1.2 row.2.2⟩
  invFun source := ⟨⟨head layer nextBound Q source, head_full layer nextBound Q source⟩,
    ⟨tail layer nextBound Q source, tail_full layer nextBound Q source⟩⟩
  left_inv row := by cases row; rfl
  right_inv source := by apply Subtype.ext; apply Subtype.ext; rfl

private theorem sum_full_rows {A : Type*} [Fintype A]
    (qualifies : A → Prop) [DecidablePred qualifies] (value : ∀ a, qualifies a → ℝ) :
    (∑ a, if h : qualifies a then value a h else 0) = ∑ a : {a // qualifies a}, value a.1 a.2 := by
  have law := Fintype.sum_subtype_add_sum_subtype qualifies
    (fun a => if h : qualifies a then value a h else 0)
  calc
    _ = (∑ a : {a // qualifies a}, if h : qualifies a.1 then value a.1 h else 0) +
        ∑ a : {a // ¬qualifies a}, if h : qualifies a.1 then value a.1 h else 0 := law.symm
    _ = _ := by
      have present : (∑ a : {a // qualifies a}, if h : qualifies a.1 then value a.1 h else 0) =
          ∑ a : {a // qualifies a}, value a.1 a.2 :=
        Finset.sum_congr rfl (fun a _ => dite_eq_left a.2)
      have absent : (∑ a : {a // ¬qualifies a}, if h : qualifies a.1 then value a.1 h else 0) = 0 :=
        Finset.sum_eq_zero (fun a _ => dite_eq_right a.2)
      rw [present, absent, add_zero]

variable (positiveQ : ∀ label ∈ Q, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (forest : Equation571InitialGainForest H0),
    forest.Edge → InitialLinkBoundaryConvention)

include positiveQ in
private theorem upperBounds (upper : Upper layer Q)
    (line : (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.data.incidence.Line) :
    (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.labels line ∈
      Finset.Icc 1 ((normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.labels.labelSet.sup id) := by
  let M := (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1
  have member : M.labels line ∈ M.labels.labelSet := (M.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  refine Finset.mem_Icc.mpr ⟨?_, Finset.le_sup (f := id) member⟩
  change M.labels line ∈ (definition514QNormalizedLabeledMolecule
    (⟨Quotient.out upper.1, ∅, Finset.empty_subset _⟩ :
      Definition514MarkedExactFAtRoot (layerCaps parameters (layer.1 + 1)) (layer.1 + 1) Q)).labels.labelSet at member
  rw [definition514QNormalizedLabeledMolecule_labelSet] at member
  rcases Finset.mem_union.mp member with root | nonroot
  · exact positiveQ _ root
  · have lower : Q.sup id + 1 ≤ M.labels line := (Finset.mem_Icc.mp nonroot).1
    exact (Nat.succ_le_succ (Nat.zero_le (Q.sup id))).trans lower

include positiveQ in
private theorem previous_positive (upper : Upper layer Q) :
    ∀ label ∈ (normalizedSourceChoiceMarked (layer := layer) upper).previousLabels, 1 ≤ label := by
  intro label member
  let marked := normalizedSourceChoiceMarked (layer := layer) upper
  obtain ⟨line, named⟩ := (marked.molecule.1.labels.mem_labelSet label).mp (marked.previousLabels_subset member)
  rw [← named]
  exact (Finset.mem_Icc.mp (upperBounds layer Q positiveQ upper line)).1

private def rowValue (upper : FullUpper layer Q)
    (lower : Full layer (normalizedSourceChoiceMarked (layer := layer) upper.1).previousLabels)
    (root : LabelConfiguration d Q) : ℝ :=
  ∫ nonroot : MoleculeNonrootConfiguration d (normalizedSourceChoiceMarked (layer := layer) upper.1).molecule.1.data,
    markedPaperStepKernel (normalizedSourceChoiceMarked (layer := layer) upper.1)
      (Classical.choice (allODeletedCMolecule_nonempty_of_isFull _
        (normalizedSourceChoiceMarked (layer := layer) upper.1).molecule.1.wellFormed upper.2))
      (upperBounds layer Q positiveQ upper.1) hd positive tau
      (fun point => |fA ((layer.1 : ℝ≥0) * tau.1) point|)
      (fullSourcePaperValue lower (previous_positive layer Q positiveQ upper.1) hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) lower.1))) root nonroot

private theorem row_read (row : Rows layer Q) (root : LabelConfiguration d Q) :
    rowValue layer Q positiveQ hd positive tau fA boundaries row.1 row.2 root =
      fullSourcePaperValue (joinEquiv layer nextBound Q row) positiveQ hd positive tau fA
        (boundaries _ (forest (normalizedSections parameters) (joinEquiv layer nextBound Q row).1)) root := by
  exact (joinedSource_paperNestedWeight_succ (layer := layer) row.1.1 row.2.1 nextBound row.1.2 row.2.2
    positiveQ (previous_positive layer Q positiveQ row.1.1) hd positive tau fA boundaries
    (upperBounds layer Q positiveQ row.1.1) root).symm

/-- The complete next Choice/lower-source PAPER sum is exactly the
original full SourceChoice PAPER sum at the next layer. Each original
source has coefficient one; nonfull upper choices contribute zero. -/
theorem nextFullSourcePaperChoiceSum_eq_fullSourcePaperSum (root : LabelConfiguration d Q) :
    nextFullSourcePaperChoiceSum parameters layer hd positive tau fA boundaries Q positiveQ root =
      fullSourcePaperSum parameters (nextLayer layer nextBound) hd positive tau fA boundaries Q positiveQ root := by
  calc
    _ = ∑ upper : FullUpper layer Q, ∑ lower : Full layer
          (normalizedSourceChoiceMarked (layer := layer) upper.1).previousLabels,
        rowValue layer Q positiveQ hd positive tau fA boundaries upper lower root := by
      change (∑ upper : Upper layer Q,
        if h : (normalizedSourceChoiceMarked (layer := layer) upper).molecule.1.data.IsFull then
          ∑ lower : Full layer (normalizedSourceChoiceMarked (layer := layer) upper).previousLabels,
            rowValue layer Q positiveQ hd positive tau fA boundaries ⟨upper, h⟩ lower root
        else 0) = _
      exact sum_full_rows _ _
    _ = ∑ row : Rows layer Q,
        rowValue layer Q positiveQ hd positive tau fA boundaries row.1 row.2 root := by
      rw [Fintype.sum_sigma]
    _ = ∑ source : Full (nextLayer layer nextBound) Q,
        fullSourcePaperValue source positiveQ hd positive tau fA
          (boundaries _ (forest (normalizedSections parameters) source.1)) root :=
      Fintype.sum_equiv (joinEquiv layer nextBound Q) _ _ (fun row =>
        row_read layer nextBound Q positiveQ hd positive tau fA boundaries row root)
    _ = _ := rfl

end Flatten

variable {parameters : Proposition325Parameters}
  (layer : PositiveCumulantLayerIndex parameters.L)
  (nextBound : layer.1 + 1 ≤ parameters.L)
  (Q : Finset ℕ) (positiveQ : ∀ label ∈ Q, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (forest : Equation571InitialGainForest H0),
    forest.Edge → InitialLinkBoundaryConvention)
  (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
  (small : epsilon ≤ 1)
  (capPositive : ∀ piece : PositiveCumulantLayerIndex layer.1, 1 ≤ parameters.Lambda piece.1)
  (two : 2 ≤ parameters.Lambda (layer.1 + 1))
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (factorL1 : ∀ n : ℕ, n + 1 ≤ layer.1 + 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
  (previousL1 : ∀ H : Finset ℕ, Integrable (cumulant.coherent.value H))
  (rootCap : Q.card ≤ parameters.A (layer.1 + 1))
  (lowerBound : ∀ (H : Finset ℕ) (positiveH : ∀ label ∈ H, 1 ≤ label),
    H.card ≤ parameters.A layer.1 →
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      |cumulant.coherent.value H root| ≤
        fullSourcePaperSum parameters layer hd positive tau fA boundaries H positiveH root)

include small capPositive two f0 finite initialL1 factorL1 previousL1 rootCap lowerBound in
/-- The original next coherent cumulant obeys the original full source sum
using only the previous estimate below its actual cutoff. The existing raw
AE readback and coefficient-one head/tail reindexing are unchanged. -/
theorem ae_abs_actualNextLayerCoherentCumulant_le_fullSourcePaperSum_of_bounded_prior :
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      |(actualNextLayerCoherentCumulant (parameters := layerCaps parameters (layer.1 + 1))
        (ell := layer.1 + 1) two hd positive tau (fA ((layer.1 : ℝ≥0) * tau.1)) cumulant).coherent.value Q root| ≤
        fullSourcePaperSum parameters (nextLayer layer nextBound) hd positive tau fA boundaries Q positiveQ root := by
  have raw := ae_abs_actualNextLayerRawCumulant_le_fullSourcePaperChoiceSum_of_bounded_prior parameters layer
    hd positive tau fA boundaries Q positiveQ cumulant small capPositive two f0 finite initialL1
    factorL1 previousL1 nextBound rootCap lowerBound
  have representative := actualNextLayerCoherentCumulant_ae_eq_raw
    (parameters := layerCaps parameters (layer.1 + 1)) (ell := layer.1 + 1)
    two hd positive tau (fA ((layer.1 : ℝ≥0) * tau.1)) cumulant
    (by omega) f0 finite (factorL1 layer.1 le_rfl) previousL1 Q
  filter_upwards [raw, representative] with root bounded equal
  rw [equal]
  exact bounded.trans_eq
    (nextFullSourcePaperChoiceSum_eq_fullSourcePaperSum layer nextBound Q positiveQ hd positive tau fA boundaries root)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourcePaperRecurrence
