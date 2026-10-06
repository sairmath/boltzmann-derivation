module

public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationSplice
public import Boltzmann.HardSphere.Section5StructuralSpliceInputDensity
public import Boltzmann.Kinetic.Mass

/-!
# The actual appended truncation source's birth configuration chart

The unchanged lower configuration and the literal terminal lines outside H
are the coordinates of the SAME appended candidate. The original birth-line
bijection supplies the line partition. The pure coordinate chart is also the
output chart's last assembly map. Only the input chart shears the new terminal
coordinates backwards by their original birth time i * tau. No physical
support, fiber identity, density, or target integral is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointBirthChart
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourcePaperSum Section5InitialGainRecursiveSource
open Section5FullSourcePaperHistory (normalizedSections)
open Section15StructuralEngine Section5SpliceDensity
open Section6ActualTruncationPreviousCorrelationSource
open Section6ActualPositiveLayerTruncationSplice
open scoped NNReal ENNReal
noncomputable section

abbrev actualJointBirthLowerSequence {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (source : FullSource parameters i H) :=
  Section15StructuralSequence.ofRegular
    (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)

abbrev actualJointBirthTop {ell s : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s) :=
  (remark513NormalizedOneLayerMolecule M s roots).molecule

abbrev actualJointBirthTopBorn {ell s : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount) :=
  {line : (actualJointBirthTop M roots).data.incidence.Line //
    (actualJointBirthTop M roots).labels line ∉ H.1}

local instance {ell s : ℕ} (M : Definition57OneLayerMolecule ell)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount) :
    Fintype (actualJointBirthTopBorn M roots H) := by
  classical
  dsimp only [actualJointBirthTopBorn]
  infer_instance

local instance {d ell s : ℕ} (M : Definition57OneLayerMolecule ell)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount) :
    MeasureSpace (actualJointBirthTopBorn M roots H → PhasePoint d) :=
  MeasureSpace.pi

private theorem previous_included {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount) :
    H.1 ⊆ (actualJointBirthTop M roots).labels.labelSet := by
  have normalized := remark513CanonicalOneLayerNormalizedLabelSet M s roots
  rw [normalized]
  change H.1 ⊆ Finset.Icc 1 M.molecule.data.incidence.particleLineNumber
  rw [M.molecule.data.incidence.particleLineNumber_eq_lineCount]
  exact H.2

abbrev actualJointBirthSequence {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
    (nextBound : i.1 + 1 ≤ parameters.L)
    (M : Definition57OneLayerMolecule (i.1 + 1))
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (H : RetainedSets M.molecule.data.incidence.lineCount)
    (source : FullSource parameters i H.1) :=
  appendSequence
    (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
    nextBound (actualJointBirthTop M roots) M.isSingleLayerAt (previous_included M roots H)

private def retainedTransport {first second : LabeledMolecule} {R T : Finset ℕ}
    (samePiece : first = second) (sameRoots : R = T) :
    {line : first.data.incidence.Line // first.labels line ∉ R} ≃
      {line : second.data.incidence.Line // second.labels line ∉ T} := by
  cases samePiece
  cases sameRoots
  exact Equiv.refl _

private def lineTransport {first second : LabeledMolecule} (same : first = second) :
    first.data.incidence.Line ≃ second.data.incidence.Line := by
  cases same
  exact Equiv.refl _

private theorem lineTransport_label {first second : LabeledMolecule}
    (same : first = second) (line : first.data.incidence.Line) :
    second.labels (lineTransport same line) = first.labels line := by
  cases same
  rfl

private theorem lineTransport_apply {first second : LabeledMolecule}
    (same : first = second) (line : first.data.incidence.Line) :
    lineTransport same line = same ▸ line := by
  cases same
  rfl

private theorem retainedTransport_val {first second : LabeledMolecule} {R T : Finset ℕ}
    (same : first = second) (sameRoots : R = T)
    (line : {line : first.data.incidence.Line // first.labels line ∉ R}) :
    (retainedTransport same sameRoots line).1 = lineTransport same line.1 := by
  cases same
  cases sameRoots
  rfl

private def rootTransport {first second : LabeledMolecule} (same : first = second) :
    RootLine first.data.layers ≃ RootLine second.data.layers := by
  cases same
  exact Equiv.refl _

private theorem rootTransport_val {first second : LabeledMolecule}
    (same : first = second) (line : RootLine first.data.layers) :
    (rootTransport same line).1 = lineTransport same line.1 := by
  cases same
  rfl

private def punitSigma (α : Type*) : α ≃ (Σ _ : PUnit.{1}, α) where
  toFun point := ⟨PUnit.unit, point⟩
  invFun point := point.2
  left_inv _ := rfl
  right_inv point := by rcases point with ⟨⟨⟩, point⟩; rfl

variable {parameters : Proposition325Parameters}
  {i : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (nextBound : i.1 + 1 ≤ parameters.L)
  (M : Definition57OneLayerMolecule (i.1 + 1))
  (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
  (H : RetainedSets M.molecule.data.incidence.lineCount)
  (source : FullSource parameters i H.1)

private abbrev retained {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (S : Section15StructuralSequence parameters ell G) :=
  Σ piece : PositiveCumulantLayerIndex ell.1,
    {line : (S.pieces piece).1.data.incidence.Line //
      (S.pieces piece).1.labels line ∉ S.roots (equation587PreviousRootIndex piece)}

def actualJointBirthLowerPieceIndex (piece : PositiveCumulantLayerIndex i.1) :
    PositiveCumulantLayerIndex (nextIndex i nextBound).1 :=
  ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1,
    (Finset.mem_Icc.mp piece.2).2.trans (Nat.le_succ i.1)⟩⟩

private theorem prior_include (piece : PositiveCumulantLayerIndex i.1) :
    priorIndex nextBound (actualJointBirthLowerPieceIndex nextBound piece) (Finset.mem_Icc.mp piece.2).2 = piece :=
  Subtype.ext rfl

theorem actualJointBirthLowerPiece_eq (piece : PositiveCumulantLayerIndex i.1) :
    ((actualJointBirthSequence nextBound M roots H source).pieces (actualJointBirthLowerPieceIndex nextBound piece)).1 =
      ((actualJointBirthLowerSequence source).pieces piece).1 := by
  exact (appendPiece_lower (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1) nextBound (actualJointBirthTop M roots)
    M.isSingleLayerAt (actualJointBirthLowerPieceIndex nextBound piece) (Finset.mem_Icc.mp piece.2).2).trans
    (congrArg (fun k => ((Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1).pieces k).1) (prior_include nextBound piece))

/-- Transport the SAME original lower piece line into the unchanged
lower piece of the actual append; no labels are reassigned. -/
def actualJointBirthLowerPieceLine (piece : PositiveCumulantLayerIndex i.1)
    (line : ((actualJointBirthLowerSequence source).pieces piece).1.data.incidence.Line) :
    ((actualJointBirthSequence nextBound M roots H source).pieces
      (actualJointBirthLowerPieceIndex nextBound piece)).1.data.incidence.Line :=
  lineTransport (actualJointBirthLowerPiece_eq nextBound M roots H source piece).symm line

theorem actualJointBirthLowerPieceLine_eq (piece : PositiveCumulantLayerIndex i.1)
    (line : ((actualJointBirthLowerSequence source).pieces piece).1.data.incidence.Line) :
    actualJointBirthLowerPieceLine nextBound M roots H source piece line =
      (actualJointBirthLowerPiece_eq nextBound M roots H source piece).symm ▸ line :=
  lineTransport_apply (actualJointBirthLowerPiece_eq nextBound M roots H source piece).symm line

private theorem included_previous (piece : PositiveCumulantLayerIndex i.1) :
    (actualJointBirthSequence nextBound M roots H source).roots
        (equation587PreviousRootIndex (actualJointBirthLowerPieceIndex nextBound piece)) =
      (actualJointBirthLowerSequence source).roots (equation587PreviousRootIndex piece) := by
  have bounded : (equation587PreviousRootIndex (actualJointBirthLowerPieceIndex nextBound piece)).1 ≤ i.1 :=
    (Nat.sub_le piece.1 1).trans (Finset.mem_Icc.mp piece.2).2
  change appendRoots (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
    nextBound (actualJointBirthTop M roots)
    (equation587PreviousRootIndex (actualJointBirthLowerPieceIndex nextBound piece)) = _
  rw [appendRoots_lower (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1) nextBound (actualJointBirthTop M roots) _ bounded]
  rfl

private abbrev terminal := equation587TerminalPositiveLayer (nextIndex i nextBound)

private theorem terminal_piece :
    ((actualJointBirthSequence nextBound M roots H source).pieces (terminal nextBound)).1 =
      actualJointBirthTop M roots := by
  exact appendPiece_terminal (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1) nextBound (actualJointBirthTop M roots)
    M.isSingleLayerAt (terminal nextBound) (by change ¬ i.1 + 1 ≤ i.1; omega)

private theorem terminal_previous :
    (actualJointBirthSequence nextBound M roots H source).roots
      (equation587PreviousRootIndex (terminal nextBound)) = H.1 := by
  change appendRoots (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
    nextBound (actualJointBirthTop M roots) (equation587PreviousRootIndex (terminal nextBound)) = _
  rw [appendRoots_lower (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1) nextBound (actualJointBirthTop M roots) _ (by
    change i.1 + 1 - 1 ≤ i.1
    omega)]
  exact (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1).terminalRoot_eq

private theorem initial_roots :
    (actualJointBirthSequence nextBound M roots H source).roots (equation588ZeroRootIndex (nextIndex i nextBound)) =
      (actualJointBirthLowerSequence source).roots (equation588ZeroRootIndex i) := by
  change appendRoots (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1)
    nextBound (actualJointBirthTop M roots) (equation588ZeroRootIndex (nextIndex i nextBound)) = _
  rw [appendRoots_lower (Section5InitialGainRecursiveSource.sequence (normalizedSections parameters) source.1) nextBound (actualJointBirthTop M roots) _ (Nat.zero_le _)]
  rfl

private def pieceIndexEquiv :
    PositiveCumulantLayerIndex i.1 ⊕ PUnit.{1} ≃ PositiveCumulantLayerIndex (nextIndex i nextBound).1 where
  toFun index := match index with
    | .inl piece => actualJointBirthLowerPieceIndex nextBound piece
    | .inr _ => terminal nextBound
  invFun piece := if bounded : piece.1 ≤ i.1 then
    .inl (priorIndex nextBound piece bounded) else .inr PUnit.unit
  left_inv index := by
    cases index with
    | inl piece =>
      change (if bounded : piece.1 ≤ i.1 then
        Sum.inl (priorIndex nextBound (actualJointBirthLowerPieceIndex nextBound piece) bounded)
        else Sum.inr PUnit.unit) = Sum.inl piece
      rw [dite_eq_left (Finset.mem_Icc.mp piece.2).2]
      exact congrArg Sum.inl (prior_include nextBound piece)
    | inr unitValue =>
      cases unitValue
      dsimp only
      rw [dite_eq_right (by change ¬ i.1 + 1 ≤ i.1; omega)]
  right_inv piece := by
    dsimp only
    by_cases bounded : piece.1 ≤ i.1
    · rw [dite_eq_left bounded]
      exact Subtype.ext rfl
    · rw [dite_eq_right bounded]
      apply Subtype.ext
      have upper := (Finset.mem_Icc.mp piece.2).2
      change piece.1 ≤ i.1 + 1 at upper
      change i.1 + 1 = piece.1
      omega

private abbrev wholeRetainedFiber (piece : PositiveCumulantLayerIndex (nextIndex i nextBound).1) :=
  {line : ((actualJointBirthSequence nextBound M roots H source).pieces piece).1.data.incidence.Line //
    ((actualJointBirthSequence nextBound M roots H source).pieces piece).1.labels line ∉
      (actualJointBirthSequence nextBound M roots H source).roots (equation587PreviousRootIndex piece)}

private abbrev splitRetainedFiber (index : PositiveCumulantLayerIndex i.1 ⊕ PUnit.{1}) :=
  match index with
  | .inl piece => {line : ((actualJointBirthLowerSequence source).pieces piece).1.data.incidence.Line //
      ((actualJointBirthLowerSequence source).pieces piece).1.labels line ∉ (actualJointBirthLowerSequence source).roots (equation587PreviousRootIndex piece)}
  | .inr _ => actualJointBirthTopBorn M roots H

private def retainedFiberEquiv (index : PositiveCumulantLayerIndex i.1 ⊕ PUnit.{1}) :
    splitRetainedFiber M roots H source index ≃
      wholeRetainedFiber nextBound M roots H source (pieceIndexEquiv nextBound index) := by
  cases index with
  | inl piece =>
    exact retainedTransport (actualJointBirthLowerPiece_eq nextBound M roots H source piece).symm
      (included_previous nextBound M roots H source piece).symm
  | inr unitValue =>
    cases unitValue
    exact retainedTransport (terminal_piece nextBound M roots H source).symm
      (terminal_previous nextBound M roots H source).symm

private def retainedAppendEquiv :
    retained (actualJointBirthLowerSequence source) ⊕ actualJointBirthTopBorn M roots H ≃
      (Σ piece, wholeRetainedFiber nextBound M roots H source piece) :=
  (Equiv.sumCongr (Equiv.refl _) (punitSigma (actualJointBirthTopBorn M roots H))).trans
    ((Equiv.sumSigmaDistrib (splitRetainedFiber M roots H source)).symm.trans
      ((Equiv.sigmaCongrRight (retainedFiberEquiv nextBound M roots H source)).trans
        (Equiv.sigmaCongrLeft (pieceIndexEquiv nextBound))))

private def birthAppendEquiv :
    ((retained (actualJointBirthLowerSequence source) ⊕
      {label : ℕ // label ∈ (actualJointBirthLowerSequence source).roots (equation588ZeroRootIndex i)}) ⊕ actualJointBirthTopBorn M roots H) ≃
    ((Σ piece, wholeRetainedFiber nextBound M roots H source piece) ⊕
      {label : ℕ // label ∈ (actualJointBirthSequence nextBound M roots H source).roots
        (equation588ZeroRootIndex (nextIndex i nextBound))}) :=
  (Equiv.sumAssoc _ _ _).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      ((Equiv.sumAssoc _ _ _).symm.trans
        (Equiv.sumCongr (retainedAppendEquiv nextBound M roots H source)
          (Equiv.subtypeEquivRight (fun label => by
            rw [initial_roots nextBound M roots H source])))))

/-- The lower candidate and exactly the original terminal lines outside H
partition the SAME appended candidate's lines. -/
def actualJointBirthLineEquiv :
    (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source)).incidence.Line ⊕ actualJointBirthTopBorn M roots H ≃
      (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthSequence nextBound M roots H source)).incidence.Line :=
  (Equiv.sumCongr (structuralBirthLineEquiv (actualJointBirthLowerSequence source)).symm (Equiv.refl _)).trans
    ((birthAppendEquiv nextBound M roots H source).trans
      (structuralBirthLineEquiv (actualJointBirthSequence nextBound M roots H source)))

/-- The literal terminal birth occurrence, transported only across the
existing equality between the appended terminal piece and the original top. -/
def actualJointBirthTerminalOccurrence (line : actualJointBirthTopBorn M roots H) :
    wholeRetainedFiber nextBound M roots H source (terminal nextBound) :=
  retainedTransport (terminal_piece nextBound M roots H source).symm
    (terminal_previous nextBound M roots H source).symm line

theorem actualJointBirthLineEquiv_terminal (line : actualJointBirthTopBorn M roots H) :
    actualJointBirthLineEquiv nextBound M roots H source (.inr line) =
      Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthSequence nextBound M roots H source)
        (terminal nextBound) (actualJointBirthTerminalOccurrence nextBound M roots H source line).1 := by
  rfl

private theorem lineEquiv_retained
    (piece : PositiveCumulantLayerIndex i.1)
    (line : ((actualJointBirthLowerSequence source).pieces piece).1.data.incidence.Line)
    (notPrevious : ((actualJointBirthLowerSequence source).pieces piece).1.labels line ∉
      (actualJointBirthLowerSequence source).roots (equation587PreviousRootIndex piece)) :
    actualJointBirthLineEquiv nextBound M roots H source
      (.inl (Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthLowerSequence source) piece line)) =
    Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthSequence nextBound M roots H source)
      (actualJointBirthLowerPieceIndex nextBound piece)
      (actualJointBirthLowerPieceLine nextBound M roots H source piece line) := by
  let oldBirth : retained (actualJointBirthLowerSequence source) ⊕
      {label : ℕ // label ∈ (actualJointBirthLowerSequence source).roots (equation588ZeroRootIndex i)} :=
    Sum.inl ⟨piece, ⟨line, notPrevious⟩⟩
  change actualJointBirthLineEquiv nextBound M roots H source
    (.inl (structuralBirthLineEquiv (actualJointBirthLowerSequence source) oldBirth)) = _
  calc
    _ = structuralBirthLineEquiv (actualJointBirthSequence nextBound M roots H source)
        (birthAppendEquiv nextBound M roots H source (.inl oldBirth)) := by
      change structuralBirthLineEquiv (actualJointBirthSequence nextBound M roots H source)
        (birthAppendEquiv nextBound M roots H source
          (.inl ((structuralBirthLineEquiv (actualJointBirthLowerSequence source)).symm
            (structuralBirthLineEquiv (actualJointBirthLowerSequence source) oldBirth)))) = _
      rw [Equiv.symm_apply_apply]
    _ = _ := by
      change Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthSequence nextBound M roots H source)
        (actualJointBirthLowerPieceIndex nextBound piece)
        ((retainedTransport (actualJointBirthLowerPiece_eq nextBound M roots H source piece).symm
          (included_previous nextBound M roots H source piece).symm ⟨line, notPrevious⟩).1) = _
      rw [retainedTransport_val]
      rfl

private def initialLabel
    (label : {label : ℕ // label ∈
      (actualJointBirthLowerSequence source).roots (equation588ZeroRootIndex i)}) :
    {label : ℕ // label ∈ (actualJointBirthSequence nextBound M roots H source).roots
      (equation588ZeroRootIndex (nextIndex i nextBound))} :=
  ⟨label.1, by rw [initial_roots nextBound M roots H source]; exact label.2⟩

private theorem lineEquiv_initial
    (label : {label : ℕ // label ∈
      (actualJointBirthLowerSequence source).roots (equation588ZeroRootIndex i)}) :
    actualJointBirthLineEquiv nextBound M roots H source
      (.inl (structuralBirthLineEquiv (actualJointBirthLowerSequence source) (.inr label))) =
      structuralBirthLineEquiv (actualJointBirthSequence nextBound M roots H source)
        (.inr (initialLabel nextBound M roots H source label)) := by
  calc
    _ = structuralBirthLineEquiv (actualJointBirthSequence nextBound M roots H source)
        (birthAppendEquiv nextBound M roots H source (.inl (.inr label))) := by
      change structuralBirthLineEquiv (actualJointBirthSequence nextBound M roots H source)
        (birthAppendEquiv nextBound M roots H source
          (.inl ((structuralBirthLineEquiv (actualJointBirthLowerSequence source)).symm
            (structuralBirthLineEquiv (actualJointBirthLowerSequence source) (.inr label))))) = _
      rw [Equiv.symm_apply_apply]
    _ = _ := rfl

private theorem birthInitial_eq {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (S : Section15StructuralSequence parameters ell G)
    (label : {label : ℕ // label ∈ S.roots (equation588ZeroRootIndex ell)})
    (line : (S.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line)
    (named : (S.pieces (equation588FirstPositiveLayer ell)).1.labels line = label.1) :
    structuralBirthLineEquiv S (.inr label) =
      Section15StructuralEngine.equation588PieceLineToCandidateRaw S (equation588FirstPositiveLayer ell) line := by
  have included : S.roots (equation588ZeroRootIndex ell) ⊆
      (S.pieces (equation588FirstPositiveLayer ell)).1.labels.labelSet := by
    rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
    exact S.previousRoot_subset_labelSet _
  change Section15StructuralEngine.equation588PieceLineToCandidateRaw S (equation588FirstPositiveLayer ell)
    (((S.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv
      (S.roots (equation588ZeroRootIndex ell)) included).symm label).1 = _
  apply congrArg (Section15StructuralEngine.equation588PieceLineToCandidateRaw S (equation588FirstPositiveLayer ell))
  apply (S.pieces (equation588FirstPositiveLayer ell)).1.labels.injective
  exact ((S.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv_symm_label
    _ included label).trans named.symm

private theorem rawLine_cast {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (S : Section15StructuralSequence parameters ell G)
    {first second : PositiveCumulantLayerIndex ell.1} (same : first = second)
    (line : (S.pieces first).1.data.incidence.Line) :
    Section15StructuralEngine.equation588PieceLineToCandidateRaw S second (same ▸ line) =
      Section15StructuralEngine.equation588PieceLineToCandidateRaw S first line := by
  cases same
  rfl

private theorem pieceLabel_cast {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (S : Section15StructuralSequence parameters ell G)
    {first second : PositiveCumulantLayerIndex ell.1} (same : first = second)
    (line : (S.pieces first).1.data.incidence.Line) :
    (S.pieces second).1.labels (same ▸ line) = (S.pieces first).1.labels line := by
  cases same
  rfl

private theorem raw_interface {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (S : Section15StructuralSequence parameters ell G)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (line : RootLine (S.pieces current).1.data.layers) :
    Section15StructuralEngine.equation588PieceLineToCandidateRaw S current line.1 =
      Section15StructuralEngine.equation588PieceLineToCandidateRaw S next (S.interfaceLineEquiv current next adjacent line).1 :=
  congrArg (Section15StructuralEngine.equation588PushoutLineEquivIdentity S)
    (Section15StructuralEngine.equation588PushoutLineMk_interface_eq S current next adjacent line)

private theorem interface_transport
    (current next : PositiveCumulantLayerIndex i.1) (adjacent : current.1 + 1 = next.1)
    (line : RootLine ((actualJointBirthLowerSequence source).pieces current).1.data.layers) :
    ((actualJointBirthSequence nextBound M roots H source).interfaceLineEquiv
      (actualJointBirthLowerPieceIndex nextBound current)
      (actualJointBirthLowerPieceIndex nextBound next) adjacent
      (rootTransport (actualJointBirthLowerPiece_eq nextBound M roots H source current).symm line)).1 =
      actualJointBirthLowerPieceLine nextBound M roots H source next
        ((actualJointBirthLowerSequence source).interfaceLineEquiv current next adjacent line).1 := by
  apply ((actualJointBirthSequence nextBound M roots H source).pieces
    (actualJointBirthLowerPieceIndex nextBound next)).1.labels.injective
  rw [(actualJointBirthSequence nextBound M roots H source).interfaceLineEquiv_label]
  rw [rootTransport_val, lineTransport_label]
  rw [actualJointBirthLowerPieceLine, lineTransport_label]
  exact ((actualJointBirthLowerSequence source).interfaceLineEquiv_label current next adjacent line).symm

private theorem rawEqual_transport
    (first second : Section15StructuralEngine.Equation588TaggedLine (actualJointBirthLowerSequence source))
    (equal : Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthLowerSequence source) first.1 first.2 =
      Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthLowerSequence source) second.1 second.2) :
    Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthSequence nextBound M roots H source)
        (actualJointBirthLowerPieceIndex nextBound first.1)
        (actualJointBirthLowerPieceLine nextBound M roots H source first.1 first.2) =
      Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthSequence nextBound M roots H source)
        (actualJointBirthLowerPieceIndex nextBound second.1)
        (actualJointBirthLowerPieceLine nextBound M roots H source second.1 second.2) := by
  have same := (Section15StructuralEngine.equation588PushoutLineEquivIdentity (actualJointBirthLowerSequence source)).injective equal
  have related := (Section15StructuralEngine.equation588PushoutLineMk_eq_iff (actualJointBirthLowerSequence source) first second).mp same
  clear equal same
  induction related with
  | rel first second step =>
    rcases step with ⟨current, next, adjacent, line, rfl, rfl⟩
    have wholeRaw := raw_interface (actualJointBirthSequence nextBound M roots H source)
      (actualJointBirthLowerPieceIndex nextBound current)
      (actualJointBirthLowerPieceIndex nextBound next) adjacent
      (rootTransport (actualJointBirthLowerPiece_eq nextBound M roots H source current).symm line)
    rw [interface_transport, rootTransport_val] at wholeRaw
    exact wholeRaw
  | refl _ => rfl
  | symm _ _ _ induction => exact induction.symm
  | trans _ _ _ _ _ first second => exact first.trans second

private theorem lineEquiv_first_initial
    (label : {label : ℕ // label ∈
      (actualJointBirthLowerSequence source).roots (equation588ZeroRootIndex i)})
    (line : ((actualJointBirthLowerSequence source).pieces
      (equation588FirstPositiveLayer i)).1.data.incidence.Line)
    (named : ((actualJointBirthLowerSequence source).pieces
      (equation588FirstPositiveLayer i)).1.labels line = label.1) :
    actualJointBirthLineEquiv nextBound M roots H source
      (.inl (Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthLowerSequence source)
        (equation588FirstPositiveLayer i) line)) =
      Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthSequence nextBound M roots H source)
        (actualJointBirthLowerPieceIndex nextBound (equation588FirstPositiveLayer i))
        (actualJointBirthLowerPieceLine nextBound M roots H source (equation588FirstPositiveLayer i) line) := by
  have oldRead := birthInitial_eq (actualJointBirthLowerSequence source) label line named
  have indexRead : actualJointBirthLowerPieceIndex nextBound (equation588FirstPositiveLayer i) =
      equation588FirstPositiveLayer (nextIndex i nextBound) := Subtype.ext rfl
  let mapped := actualJointBirthLowerPieceLine nextBound M roots H source (equation588FirstPositiveLayer i) line
  let firstLine : ((actualJointBirthSequence nextBound M roots H source).pieces
      (equation588FirstPositiveLayer (nextIndex i nextBound))).1.data.incidence.Line := indexRead ▸ mapped
  have wholeNamed : ((actualJointBirthSequence nextBound M roots H source).pieces
      (equation588FirstPositiveLayer (nextIndex i nextBound))).1.labels firstLine =
      (initialLabel nextBound M roots H source label).1 := by
    change ((actualJointBirthSequence nextBound M roots H source).pieces
      (equation588FirstPositiveLayer (nextIndex i nextBound))).1.labels (indexRead ▸ mapped) = label.1
    exact (pieceLabel_cast (actualJointBirthSequence nextBound M roots H source) indexRead mapped).trans
      ((lineTransport_label (actualJointBirthLowerPiece_eq nextBound M roots H source
        (equation588FirstPositiveLayer i)).symm line).trans named)
  rw [← oldRead, lineEquiv_initial]
  exact (birthInitial_eq (actualJointBirthSequence nextBound M roots H source)
    (initialLabel nextBound M roots H source label) firstLine wholeNamed).trans
      (rawLine_cast (actualJointBirthSequence nextBound M roots H source) indexRead mapped)

/-- Every original lower piece occurrence, including H0 and later roots,
commutes with the actual append line chart. Original quotient generators
are transported along the SAME interfaces; equal unrelated labels are
never used as a gluing rule. This is the owner equation for each old flow. -/
theorem actualJointBirthLineEquiv_lower_piece
    (piece : PositiveCumulantLayerIndex i.1)
    (line : ((actualJointBirthLowerSequence source).pieces piece).1.data.incidence.Line) :
    actualJointBirthLineEquiv nextBound M roots H source
      (.inl (Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthLowerSequence source) piece line)) =
      Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthSequence nextBound M roots H source)
        (actualJointBirthLowerPieceIndex nextBound piece)
        (actualJointBirthLowerPieceLine nextBound M roots H source piece line) := by
  generalize birthEq : (structuralBirthLineEquiv (actualJointBirthLowerSequence source)).symm
      (Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthLowerSequence source) piece line) = birth
  have birthRead : structuralBirthLineEquiv (actualJointBirthLowerSequence source) birth =
      Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthLowerSequence source) piece line := by
    rw [← birthEq]
    exact (structuralBirthLineEquiv (actualJointBirthLowerSequence source)).apply_symm_apply _
  cases birth with
  | inl retained =>
    rcases retained with ⟨birthPiece, birthLine, notPrevious⟩
    change Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthLowerSequence source) birthPiece birthLine =
      Section15StructuralEngine.equation588PieceLineToCandidateRaw (actualJointBirthLowerSequence source) piece line at birthRead
    exact (congrArg (fun raw => actualJointBirthLineEquiv nextBound M roots H source (.inl raw)) birthRead.symm).trans
      ((lineEquiv_retained nextBound M roots H source birthPiece birthLine notPrevious).trans
        (rawEqual_transport nextBound M roots H source ⟨birthPiece, birthLine⟩ ⟨piece, line⟩ birthRead))
  | inr label =>
    have included : (actualJointBirthLowerSequence source).roots (equation588ZeroRootIndex i) ⊆
        ((actualJointBirthLowerSequence source).pieces (equation588FirstPositiveLayer i)).1.labels.labelSet := by
      rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex i]
      exact (actualJointBirthLowerSequence source).previousRoot_subset_labelSet _
    let firstLine := (((actualJointBirthLowerSequence source).pieces (equation588FirstPositiveLayer i)).1.labels.linesLabeledByEquiv
      ((actualJointBirthLowerSequence source).roots (equation588ZeroRootIndex i)) included).symm label
    have named := ((actualJointBirthLowerSequence source).pieces (equation588FirstPositiveLayer i)).1.labels.linesLabeledByEquiv_symm_label
      _ included label
    have rawRead := (birthInitial_eq (actualJointBirthLowerSequence source) label firstLine.1 named).symm.trans birthRead
    exact (congrArg (fun raw => actualJointBirthLineEquiv nextBound M roots H source (.inl raw)) rawRead.symm).trans
      ((lineEquiv_first_initial nextBound M roots H source label firstLine.1 named).trans
        (rawEqual_transport nextBound M roots H source
          ⟨equation588FirstPositiveLayer i, firstLine.1⟩ ⟨piece, line⟩ rawRead))

private theorem birth_start {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {G : Finset ℕ}
    (S : Section15StructuralSequence parameters ell G)
    (birth : retained S ⊕ {label : ℕ // label ∈ S.roots (equation588ZeroRootIndex ell)}) :
    ((Section15StructuralEngine.equation588CandidateLayerData S).startLayer (structuralBirthLineEquiv S birth)).1 =
      match birth with
      | .inl born => born.1.1
      | .inr _ => 1 := by
  cases birth with
  | inl born => exact structuralRetainedPiece_startLayer S born.1 born.2.1 born.2.2
  | inr label =>
    have included : S.roots (equation588ZeroRootIndex ell) ⊆
        (S.pieces (equation588FirstPositiveLayer ell)).1.labels.labelSet := by
      rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
      exact S.previousRoot_subset_labelSet _
    let firstLine := ((S.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv
      (S.roots (equation588ZeroRootIndex ell)) included).symm label
    have named := (S.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv_symm_label
      _ included label
    rw [birthInitial_eq S label firstLine.1 named]
    exact Section15StructuralEngine.equation588FirstPieceLineToCandidateRaw_startLayer_eq_one S firstLine.1

/-- The original lower birth clock is unchanged for every lower line,
including the initial boundary and lines with no atoms. -/
theorem actualJointBirthLineEquiv_lower_startLayer
    (line : (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source)).incidence.Line) :
    ((Section15StructuralEngine.equation588CandidateLayerData (actualJointBirthSequence nextBound M roots H source)).startLayer
      (actualJointBirthLineEquiv nextBound M roots H source (.inl line))).1 =
      ((Section15StructuralEngine.equation588CandidateLayerData (actualJointBirthLowerSequence source)).startLayer line).1 := by
  generalize birthEq : (structuralBirthLineEquiv (actualJointBirthLowerSequence source)).symm line = birth
  have birthRead : structuralBirthLineEquiv (actualJointBirthLowerSequence source) birth = line := by
    rw [← birthEq]
    exact (structuralBirthLineEquiv (actualJointBirthLowerSequence source)).apply_symm_apply line
  rw [← birthRead]
  have moved : actualJointBirthLineEquiv nextBound M roots H source
      (.inl (structuralBirthLineEquiv (actualJointBirthLowerSequence source) birth)) =
      structuralBirthLineEquiv (actualJointBirthSequence nextBound M roots H source)
        (birthAppendEquiv nextBound M roots H source (.inl birth)) := by
    change structuralBirthLineEquiv (actualJointBirthSequence nextBound M roots H source)
      (birthAppendEquiv nextBound M roots H source
        (.inl ((structuralBirthLineEquiv (actualJointBirthLowerSequence source)).symm
          (structuralBirthLineEquiv (actualJointBirthLowerSequence source) birth)))) = _
    rw [Equiv.symm_apply_apply]
  rw [moved, birth_start, birth_start]
  cases birth <;> rfl

/-- A new terminal line starts at exactly i+1, so its original T1 duration
is i*tau rather than zero. -/
theorem actualJointBirthLineEquiv_terminal_startLayer (line : actualJointBirthTopBorn M roots H) :
    ((Section15StructuralEngine.equation588CandidateLayerData (actualJointBirthSequence nextBound M roots H source)).startLayer
      (actualJointBirthLineEquiv nextBound M roots H source (.inr line))).1 = i.1 + 1 := by
  rw [actualJointBirthLineEquiv_terminal]
  exact structuralRetainedPiece_startLayer (actualJointBirthSequence nextBound M roots H source)
    (terminal nextBound) (actualJointBirthTerminalOccurrence nextBound M roots H source line).1
    (actualJointBirthTerminalOccurrence nextBound M roots H source line).2

private def particleEquiv :
    Fin (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source)).incidence.lineCount ⊕
      actualJointBirthTopBorn M roots H ≃
      Fin (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthSequence nextBound M roots H source)).incidence.lineCount :=
  (Equiv.sumCongr Identity.equivFin.symm (Equiv.refl _)).trans
    ((actualJointBirthLineEquiv nextBound M roots H source).trans Identity.equivFin)

/-- The pure coordinate assembly shared by the original joint output chart.
No birth-time shear occurs in this equivalence. -/
def actualJointBirthCoordinateEquiv {d : ℕ} :
    Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source)).incidence.lineCount ×
      (actualJointBirthTopBorn M roots H → PhasePoint d) ≃ᵐ
      Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthSequence nextBound M roots H source)).incidence.lineCount :=
  (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Fin (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source)).incidence.lineCount ⊕
        actualJointBirthTopBorn M roots H => PhasePoint d)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d)
      (particleEquiv nextBound M roots H source))

theorem measurePreserving_actualJointBirthCoordinateEquiv {d : ℕ} :
    MeasurePreserving (actualJointBirthCoordinateEquiv (d := d) nextBound M roots H source) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => PhasePoint d)
    (particleEquiv nextBound M roots H source)).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => PhasePoint d))

theorem actualJointBirthCoordinateEquiv_lower {d : ℕ}
    (input : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source)).incidence.lineCount ×
      (actualJointBirthTopBorn M roots H → PhasePoint d))
    (line : (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source)).incidence.Line) :
    actualJointBirthCoordinateEquiv nextBound M roots H source input
      (Identity.equivFin (actualJointBirthLineEquiv nextBound M roots H source (.inl line))) =
      input.1 (Identity.equivFin line) := by
  simp only [actualJointBirthCoordinateEquiv, MeasurableEquiv.coe_trans,
    Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  have read := Equiv.piCongrLeft_sumInl (fun _ => PhasePoint d)
    (particleEquiv nextBound M roots H source) input.1 input.2 (Identity.equivFin line)
  simpa only [particleEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.symm_apply_apply] using read

theorem actualJointBirthCoordinateEquiv_terminal {d : ℕ}
    (input : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source)).incidence.lineCount ×
      (actualJointBirthTopBorn M roots H → PhasePoint d)) (line : actualJointBirthTopBorn M roots H) :
    actualJointBirthCoordinateEquiv nextBound M roots H source input
      (Identity.equivFin (actualJointBirthLineEquiv nextBound M roots H source (.inr line))) = input.2 line := by
  simp only [actualJointBirthCoordinateEquiv, MeasurableEquiv.coe_trans,
    Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  have read := Equiv.piCongrLeft_sumInr (fun _ => PhasePoint d)
    (particleEquiv nextBound M roots H source) input.1 input.2 line
  simpa only [particleEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inr, Equiv.refl_apply] using read

private def terminalInverseBirthShear {d : ℕ} :
    (actualJointBirthTopBorn M roots H → PhasePoint d) ≃ᵐ (actualJointBirthTopBorn M roots H → PhasePoint d) :=
  MeasurableEquiv.piCongrRight (fun _ =>
    Kinetic.freeTransportMeasurableEquiv (-((i.1 : ℝ) * (parameters.tau.1 : ℝ))))

/-- The actual whole clock-zero input chart. The unchanged lower input is
assembled with the literal top births pulled back by exactly i * tau. -/
def actualPositiveLayerTruncationJointBirthChart {d : ℕ} :
    Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source)).incidence.lineCount ×
      (actualJointBirthTopBorn M roots H → PhasePoint d) ≃ᵐ
      Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthSequence nextBound M roots H source)).incidence.lineCount :=
  ((MeasurableEquiv.refl _).prodCongr (terminalInverseBirthShear (parameters := parameters) (i := i) M roots H)).trans
    (actualJointBirthCoordinateEquiv nextBound M roots H source)

theorem measurePreserving_actualPositiveLayerTruncationJointBirthChart {d : ℕ} :
    MeasurePreserving (actualPositiveLayerTruncationJointBirthChart (d := d) nextBound M roots H source)
      volume volume := by
  have shear : MeasurePreserving (terminalInverseBirthShear (parameters := parameters) (i := i) (d := d) M roots H) volume volume :=
    volume_preserving_pi (fun _ => Kinetic.measurePreserving_freeTransport
      (-((i.1 : ℝ) * (parameters.tau.1 : ℝ))))
  exact (measurePreserving_actualJointBirthCoordinateEquiv nextBound M roots H source).comp
    ((MeasurePreserving.id volume).prod shear)

theorem actualPositiveLayerTruncationJointBirthChart_lower {d : ℕ}
    (input : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source)).incidence.lineCount ×
      (actualJointBirthTopBorn M roots H → PhasePoint d))
    (line : (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source)).incidence.Line) :
    actualPositiveLayerTruncationJointBirthChart nextBound M roots H source input
      (Identity.equivFin (actualJointBirthLineEquiv nextBound M roots H source (.inl line))) =
      input.1 (Identity.equivFin line) :=
  actualJointBirthCoordinateEquiv_lower nextBound M roots H source _ line

theorem actualPositiveLayerTruncationJointBirthChart_terminal {d : ℕ}
    (input : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData (actualJointBirthLowerSequence source)).incidence.lineCount ×
      (actualJointBirthTopBorn M roots H → PhasePoint d)) (line : actualJointBirthTopBorn M roots H) :
    actualPositiveLayerTruncationJointBirthChart nextBound M roots H source input
      (Identity.equivFin (actualJointBirthLineEquiv nextBound M roots H source (.inr line))) =
      Kinetic.freeTransport (-((i.1 : ℝ) * (parameters.tau.1 : ℝ))) (input.2 line) :=
  actualJointBirthCoordinateEquiv_terminal nextBound M roots H source _ line

end
end Boltzmann.Estimates.Section6ActualPositiveLayerTruncationJointBirthChart
