module

public import Boltzmann.HardSphere.Section5InitialGainSourceDecoration
public import Boltzmann.HardSphere.Section5InitialGainStructuralGluing
public import Boltzmann.HardSphere.Section5ExceptionalTerminalPrefixFaithfulness
public import Boltzmann.HardSphere.Section5ErrorSpliceTopClusters
public import Boltzmann.HardSphere.Section5FullSourcePaperHistory
public import Boltzmann.HardSphere.Equation588CandidateTerminalRootCap

/-!
# The actual corrected prefix at its original error terminal

Instantiate the existing sequence-level append with the corrected source's
actual normalized regular pieces. Its first molecule realizes precisely the
same ordinary forest and carries all original isolated gains. No initial
support, first-forest qualification or geometric conclusion is assumed.
The existing error-splice theorem consumes these produced data with the
original terminal and prefix root caps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorSource

open Classical Boltzmann.Molecule
open Section5InitialGainRecursiveSource
open Section5FullSourcePaperHistory (normalizedSections)
open Section15StructuralEngine Section5ExceptionalTerminalPrefixFaithfulness
open Section5ErrorSplice

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {N s : ℕ}
  (two : 2 ≤ ell.1)
  (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))
  (previous : Finset ℕ)
  (included : previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
  (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous)

private def prefixLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr ⟨by omega,
    (Nat.sub_le _ _).trans (Finset.mem_Icc.mp ell.2).2⟩⟩

private abbrev priorSequence :=
  sequence (ell := prefixLayer two) (normalizedSections parameters) choice
private abbrev terminal := (fullErrorRetainedOneLayer retained).molecule
private theorem terminal_member :
    Definition57ExactIsFErrorRepresentativeAtRoot (parameters.definition57ParametersAt ell)
      ell.1 (Finset.Icc 1 s) (terminal retained) :=
  (fullErrorRetainedRepresentative_conditions retained).1.1

/-- The same exceptional native endpoint appended to the actual corrected
prefix sequence. Only the original source leaf carries additional gains. -/
def errorSourceSequence : Section15StructuralSequence parameters ell (Finset.Icc 1 s) :=
  appendErrorTerminalOfSequence two (terminal retained) (terminal_member retained) included
    (priorSequence two previous choice)

private def includePiece (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    PositiveCumulantLayerIndex ell.1 :=
  ⟨piece.1, Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp piece.2).1, (Finset.mem_Icc.mp piece.2).2.trans (Nat.sub_le _ _)⟩⟩

private theorem lower_piece (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    ((errorSourceSequence two retained previous included choice).pieces (includePiece piece)).1 =
      ((priorSequence two previous choice).pieces piece).1 :=
  appendErrorTerminalOfSequence_lower two (terminal retained) (terminal_member retained) included
    (priorSequence two previous choice) piece

/-- The terminal is the unchanged original exceptional representative. -/
theorem errorSourceSequence_top :
    ((errorSourceSequence two retained previous included choice).pieces
      (equation587TerminalPositiveLayer ell)).1 = terminal retained :=
  appendErrorTerminalOfSequence_top two (terminal retained) (terminal_member retained) included
    (priorSequence two previous choice)

/-- Every lower boundary, including the complete initial support, is kept. -/
theorem errorSourceSequence_roots (index : CumulantLayerIndex ell.1) (lower : index.1 ≤ ell.1 - 1) :
    (errorSourceSequence two retained previous included choice).roots index =
      (priorSequence two previous choice).roots
        ⟨index.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, lower⟩⟩ :=
  appendErrorTerminalOfSequence_roots two (terminal retained) (terminal_member retained) included
    (priorSequence two previous choice) index lower

/-- Fullness is inherited from the actual prefix and the original retained
error terminal; it is not a geometric/output hypothesis. -/
theorem errorSourceSequence_isFull
    (full : ∀ piece, ((priorSequence two previous choice).pieces piece).1.data.IsFull)
    (piece : PositiveCumulantLayerIndex ell.1) :
    ((errorSourceSequence two retained previous included choice).pieces piece).1.data.IsFull := by
  by_cases lower : piece.1 < ell.1
  · let old : PositiveCumulantLayerIndex (ell.1 - 1) :=
      ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, by omega⟩⟩
    have same : piece = includePiece old := Subtype.ext rfl
    rw [same, lower_piece]
    exact full old
  · have same : piece = equation587TerminalPositiveLayer ell :=
      Subtype.ext (by have upper := (Finset.mem_Icc.mp piece.2).2; change piece.1 = ell.1; omega)
    rw [same, errorSourceSequence_top]
    exact (fullErrorRetainedRepresentative_conditions retained).2

private theorem first_piece :
    ((errorSourceSequence two retained previous included choice).pieces
      (equation588FirstPositiveLayer ell)).1 =
      ((priorSequence two previous choice).pieces (equation588FirstPositiveLayer (prefixLayer two))).1 := by
  exact lower_piece two retained previous included choice
    (equation588FirstPositiveLayer (prefixLayer two))

private theorem zero_roots :
    (errorSourceSequence two retained previous included choice).roots (equation588ZeroRootIndex ell) =
      (priorSequence two previous choice).roots (equation588ZeroRootIndex (prefixLayer two)) :=
  errorSourceSequence_roots two retained previous included choice (equation588ZeroRootIndex ell) (Nat.zero_le _)

private def firstMolecule : Definition57OneLayerMolecule 1 where
  molecule := ((errorSourceSequence two retained previous included choice).pieces
    (equation588FirstPositiveLayer ell)).1
  layer_positive := le_rfl
  lowestLayer_eq := ((errorSourceSequence two retained previous included choice).piece_singleLayer
    (equation588FirstPositiveLayer ell)).1
  highestLayer_eq := ((errorSourceSequence two retained previous included choice).piece_singleLayer
    (equation588FirstPositiveLayer ell)).2

private abbrev sourceForest := forest (ell := prefixLayer two) (normalizedSections parameters) choice

/-- The original leaf realizes the actual first piece of the appended error
sequence, with no change to any edge or its label. -/
theorem errorSourceForest_realizes :
    (sourceForest two previous choice).linkForest.Realizes
      ((errorSourceSequence two retained previous included choice).pieces
        (equation588FirstPositiveLayer ell)).1 := by
  rw [first_piece]
  exact forest_realizes (ell := prefixLayer two) (normalizedSections parameters) choice

private theorem initialIncluded :
    (priorSequence two previous choice).roots (equation588ZeroRootIndex (prefixLayer two)) ⊆
      (firstMolecule two retained previous included choice).molecule.labels.labelSet := by
  change _ ⊆ ((errorSourceSequence two retained previous included choice).pieces
    (equation588FirstPositiveLayer ell)).1.labels.labelSet
  rw [first_piece]
  exact (priorSequence two previous choice).previousRoot_subset_labelSet
    (equation588FirstPositiveLayer (prefixLayer two))

/-- The actual first-piece bottom ends of all isolated vertices of the
same corrected zero leaf. No gain set or support equation is supplied. -/
def errorSourceInitialGain : InitialGainSet
    ((errorSourceSequence two retained previous included choice).pieces
      (equation588FirstPositiveLayer ell)).1.data :=
  Section5InitialGainForestRealization.gain (firstMolecule two retained previous included choice)
    (sourceForest two previous choice) (initialIncluded two retained previous included choice)
    (errorSourceForest_realizes two retained previous included choice)

/-- The actual ordinary links and selected gains recover the complete H0. -/
theorem errorSourceInitialGain_support :
    (errorSourceInitialGain two retained previous included choice).supportLabelSet
        ((errorSourceSequence two retained previous included choice).pieces
          (equation588FirstPositiveLayer ell)).1 =
      (errorSourceSequence two retained previous included choice).roots (equation588ZeroRootIndex ell) := by
  rw [zero_roots]
  exact Section5InitialGainForestRealization.gain_support_labels
    (firstMolecule two retained previous included choice) (sourceForest two previous choice)
    (initialIncluded two retained previous included choice)
    (errorSourceForest_realizes two retained previous included choice)

private theorem first_forest :
    ((errorSourceSequence two retained previous included choice).pieces
      (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
      ((errorSourceSequence two retained previous included choice).pieces
        (equation588FirstPositiveLayer ell)).1.wellFormed :=
  (sourceForest two previous choice).linkForest.bottomInitialLinkGraphIsForest_of_realizes _
    (errorSourceForest_realizes two retained previous included choice)
    (firstMolecule two retained previous included choice).lowestLayer_eq

/-- The actual terminal-anchored whole carries that one unchanged initial
gain decoration. This is the molecule used by the corrected error target. -/
def decoratedErrorSource : InitialGainMolecule :=
  structuralCandidateInitialGainMolecule (errorSourceSequence two retained previous included choice)
    (errorSourceInitialGain two retained previous included choice)

/-- One factor per isolated vertex of the original leaf, after all gluing. -/
theorem decoratedErrorSource_gain_factor (d : ℕ) (epsilon : ℝ) :
    (decoratedErrorSource two retained previous included choice).gain.factor d epsilon =
      initialLinkFarFactor d epsilon ^ (sourceForest two previous choice).gainSet.card := by
  change (structuralCandidateInitialGainSet (errorSourceSequence two retained previous included choice)
    (errorSourceInitialGain two retained previous included choice)).factor d epsilon = _
  rw [structuralCandidateInitialGainSet_factor]
  unfold InitialGainSet.factor
  exact congrArg (fun count => initialLinkFarFactor d epsilon ^ count)
    (Section5InitialGainForestRealization.gain_card (firstMolecule two retained previous included choice)
      (sourceForest two previous choice) (initialIncluded two retained previous included choice)
      (errorSourceForest_realizes two retained previous included choice))

private theorem lower_caps (previousCap : previous.card ≤ parameters.A (ell.1 - 1))
    (piece : PositiveCumulantLayerIndex ell.1) (before : piece.1 < ell.1) :
    ((errorSourceSequence two retained previous included choice).roots
      (equation587CurrentRootIndex piece)).card ≤ parameters.A piece.1 := by
  have lower : (equation587CurrentRootIndex piece).1 ≤ ell.1 - 1 := by
    change piece.1 ≤ ell.1 - 1
    omega
  rw [errorSourceSequence_roots two retained previous included choice _ lower]
  exact equation587Sequence_allRootCaps_of_terminalCap
    (priorSequence two previous choice) previousCap _

/-- Actual corrected prefixes produce genuine bounded error representatives.
The only cap inputs are the original terminal and previous root cutoffs;
first forest and complete link-or-gain support were proved above. -/
theorem decoratedErrorSource_exactIsFErrorRepresentativeBounded
    (rootCap : s ≤ parameters.A ell.1)
    (previousCap : previous.card ≤ parameters.A (ell.1 - 1)) :
    (decoratedErrorSource two retained previous included choice).ExactIsFErrorRepresentativeBounded
      (parameters.fParameters ell) := by
  have roots : (Finset.Icc 1 s).card ≤ parameters.A ell.1 := by simpa using rootCap
  unfold decoratedErrorSource errorSourceSequence appendErrorTerminalOfSequence
  exact actualErrorTerminalSplice_initialGain_exactErrorRepresentativeBounded
    _ _ _ _ _ (terminal_member retained) _ roots
    (lower_caps two retained previous included choice previousCap)
    (first_forest two retained previous included choice)
    (errorSourceInitialGain two retained previous included choice)
    (errorSourceInitialGain_support two retained previous included choice)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorSource
