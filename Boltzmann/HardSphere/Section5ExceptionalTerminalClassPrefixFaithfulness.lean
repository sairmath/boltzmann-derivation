module

public import Boltzmann.HardSphere.Section5ExceptionalTerminalPrefixFaithfulness
public import Boltzmann.HardSphere.Remark513Equation534OrbitSum

/-!
# Recover the original error class and its original regular prefix

Use the existing paper-root Definition-5.11 error quotient and its existing
chosen normalized representative. A rooted whole isomorphism restricts to
the complete actual top cut and determines this ORIGINAL terminal class.
Once the classes agree, their chosen terminal is literally the same and
the original previous-subset/prefix faithfulness theorem applies.

Every previous-label subset is retained. The original orbit permutations
and inverse factorial do not enter this injectivity statement; their finite
average must be transported by the existing Remark-5.13 weight naturality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalClassPrefixFaithfulness
open Classical Boltzmann.Molecule
open Equation587OriginalRecursiveChoices
open Section5ExceptionalTerminalPrefixFaithfulness
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s : ℕ}

private def terminalIso {H : Finset ℕ}
    (source target : Section15StructuralSequence parameters ell H)
    (sourceFull : ∀ piece, (source.pieces piece).1.data.IsFull)
    (targetFull : ∀ piece, (target.pieces piece).1.data.IsFull)
    (globalIso : LabeledMoleculeIso source.terminalAnchoredCandidate target.terminalAnchoredCandidate) :
    LabeledMoleculeIso (source.pieces (equation587TerminalPositiveLayer ell)).1
      (target.pieces (equation587TerminalPositiveLayer ell)).1 := by
  let top := equation587TerminalPositiveLayer ell
  let sourceCut := Classical.choose
    (Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso source top sourceFull)
  have sourceLine := (Classical.choose_spec
    (Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso source top sourceFull)).1
  let targetCut := Classical.choose
    (Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso target top targetFull)
  have targetLine := (Classical.choose_spec
    (Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso target top targetFull)).1
  let dataIso := (sourceCut.symm.trans
    (MoleculeDataIso.Section5LayerCut.dataIso globalIso.dataIso
      (equation588CandidatePieceLayer top) (equation588CandidatePieceLayer top) rfl
      (equation588CandidateMoleculeData_wellFormed source)
      (equation588CandidateMoleculeData_wellFormed target))).trans targetCut
  have owner (line : (source.pieces top).1.data.incidence.Line) :
      equation588PieceLineToCandidateRaw target top (dataIso.incidenceIso.lineEquiv line) =
        globalIso.dataIso.incidenceIso.lineEquiv (equation588PieceLineToCandidateRaw source top line) := by
    let cutLine := sourceCut.incidenceIso.lineEquiv.symm line
    let cutMap := MoleculeDataIso.Section5LayerCut.rawLineEquiv globalIso.dataIso
      (equation588CandidatePieceLayer top) (equation588CandidatePieceLayer top) rfl
      (equation588CandidateMoleculeData_wellFormed source) (equation588CandidateMoleculeData_wellFormed target)
    change equation588PieceLineToCandidateRaw target top
      (targetCut.incidenceIso.lineEquiv (cutMap cutLine)) = _
    rw [targetLine]
    have decoded := MoleculeDataIso.Section5LayerCut.rawLineEquiv_decode globalIso.dataIso
      (equation588CandidatePieceLayer top) (equation588CandidatePieceLayer top) rfl
      (equation588CandidateMoleculeData_wellFormed source)
      (equation588CandidateMoleculeData_wellFormed target) cutLine
    refine decoded.trans (congrArg globalIso.dataIso.incidenceIso.lineEquiv ?_)
    exact (sourceLine cutLine).symm.trans
      (congrArg (equation588PieceLineToCandidateRaw source top)
        (sourceCut.incidenceIso.lineEquiv.apply_symm_apply line))
  refine ⟨dataIso, ?_⟩
  intro line root
  have globalRoot : source.terminalAnchoredCandidate.data.layers.IsRootLine
      (equation588PieceLineToCandidateRaw source top line) :=
    ((equation588CandidateLayerData source).mem_rootLines _).mp
      (equation588TerminalRootLineEquivCandidateRootLines source ⟨line, root⟩).2
  have labels := globalIso.rootLabel_map (equation588PieceLineToCandidateRaw source top line) globalRoot
  rw [← owner line] at labels
  exact (target.terminalAnchoredCandidate_label_terminal (dataIso.incidenceIso.lineEquiv line)).symm.trans
    (labels.trans (source.terminalAnchoredCandidate_label_terminal line))

private theorem chosen_member
    (cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s) :
    Definition57ExactIsFErrorRepresentativeAtRoot (parameters.definition57ParametersAt ell)
      ell.1 (Finset.Icc 1 s)
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt ell) ell.1 s cls).1 :=
  (definition57ExactIsFErrorRepresentativeAtRoot_Icc_iff
    (parameters.definition57ParametersAt ell) ell.1 s _).mpr
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt ell) ell.1 s cls).2

variable (selectors : Sections parameters) (two : 2 ≤ ell.1)

/-- Append the existing chosen representative of the ORIGINAL error class
to the original regular prefix. The terminal uses every subset of its
literal label set, without terminal root descent or regular qualification. -/
def appendErrorClassPrefix
    (source : Σ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
      Σ previous : {previous : Finset ℕ // previous ⊆
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt ell) ell.1 s cls).1.labels.labelSet},
        SourceChoice selectors (ell.1 - 1) previous.1) :
    Section15StructuralSequence parameters ell (Finset.Icc 1 s) :=
  appendErrorTerminal selectors two
    (definition511FErrorRemark513ChosenNormalizedRepresentative
      (parameters.definition57ParametersAt ell) ell.1 s source.1).1
    (chosen_member source.1) source.2.1.2 source.2.2

private theorem append_top
    (source : Σ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
      Σ previous : {previous : Finset ℕ // previous ⊆
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt ell) ell.1 s cls).1.labels.labelSet},
        SourceChoice selectors (ell.1 - 1) previous.1) :
    ((appendErrorClassPrefix selectors two source).pieces (equation587TerminalPositiveLayer ell)).1 =
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt ell) ell.1 s source.1).1 := by
  simp only [appendErrorClassPrefix, appendErrorTerminal, section15ExceptionalSequence_piece_terminal]

/-- A genuine rooted whole isomorphism determines the ORIGINAL error class,
every selected previous label and the complete original regular prefix.
This supplies class/prefix injectivity for the finite source sum after its
original permutation average is handled; it asserts neither raw-permutation
injectivity nor surjectivity onto the complete error target. -/
theorem errorClassPrefixChoice_eq_of_wholeIso
    (first second : Σ cls : Definition511FError (parameters.definition57ParametersAt ell) ell.1 s,
      Σ previous : {previous : Finset ℕ // previous ⊆
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt ell) ell.1 s cls).1.labels.labelSet},
        SourceChoice selectors (ell.1 - 1) previous.1)
    (firstFull : ∀ piece, ((appendErrorClassPrefix selectors two first).pieces piece).1.data.IsFull)
    (secondFull : ∀ piece, ((appendErrorClassPrefix selectors two second).pieces piece).1.data.IsFull)
    (globalIso : LabeledMoleculeIso
      (appendErrorClassPrefix selectors two first).terminalAnchoredCandidate
      (appendErrorClassPrefix selectors two second).terminalAnchoredCandidate) :
    first = second := by
  have topEquivalent : LabeledMoleculeEquivalent
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt ell) ell.1 s first.1).1
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt ell) ell.1 s second.1).1 := by
    rw [← append_top selectors two first, ← append_top selectors two second]
    exact ⟨terminalIso (appendErrorClassPrefix selectors two first)
      (appendErrorClassPrefix selectors two second) firstFull secondFull globalIso⟩
  have classes : first.1 = second.1 :=
    (definition511FErrorClass_chosenNormalizedRepresentative
      (parameters.definition57ParametersAt ell) ell.1 s first.1).symm.trans
      (((definition511FErrorClass_eq_iff (parameters.definition57ParametersAt ell) ell.1 s
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt ell) ell.1 s first.1)
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt ell) ell.1 s second.1)).mpr topEquivalent).trans
          (definition511FErrorClass_chosenNormalizedRepresentative
            (parameters.definition57ParametersAt ell) ell.1 s second.1))
  rcases first with ⟨firstClass, first⟩
  rcases second with ⟨secondClass, second⟩
  dsimp only at classes
  subst secondClass
  have same := fixedErrorTerminal_prefixChoice_eq selectors two
    (definition511FErrorRemark513ChosenNormalizedRepresentative
      (parameters.definition57ParametersAt ell) ell.1 s firstClass).1
    (chosen_member firstClass) first second firstFull secondFull globalIso
  cases same
  rfl

/-- Read the actual terminal piece from a full structural source. This is
the existing cut argument, also needed when the exceptional layer is the
first layer and therefore has no positive regular prefix. -/
def full_terminalPiece_labeledIso {H : Finset ℕ}
    (source target : Section15StructuralSequence parameters ell H)
    (sourceFull : ∀ piece, (source.pieces piece).1.data.IsFull)
    (targetFull : ∀ piece, (target.pieces piece).1.data.IsFull)
    (globalIso : LabeledMoleculeIso source.terminalAnchoredCandidate target.terminalAnchoredCandidate) :
    LabeledMoleculeIso (source.pieces (equation587TerminalPositiveLayer ell)).1
      (target.pieces (equation587TerminalPositiveLayer ell)).1 :=
  terminalIso source target sourceFull targetFull globalIso

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalClassPrefixFaithfulness
