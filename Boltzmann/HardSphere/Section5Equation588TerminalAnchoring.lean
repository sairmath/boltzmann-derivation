module

public import Boltzmann.HardSphere.Equation588CandidateRepresentativeFrontier
public import Boltzmann.HardSphere.Equation588CandidateClusterRecollision
public import Boltzmann.HardSphere.Equation588CandidateCrossingRootEquiv
public import Boltzmann.HardSphere.Equation588CoherentLabelFreshening
public import Boltzmann.Molecule.Cutting.ToyPathCandidateStructure

/-!
# Kernel-free labeling of the actual equation-(5.88) candidate

Source: Remark 3.4, printed page 26, and the explicit unlabeled-piece
convention immediately before (5.88), printed pages 57--58, arXiv:2408.07818v3.

The original literal labels of the terminal piece are retained. Other
pushout owners receive genuinely fresh labels. The generated-interface
quotient, every native raw carrier, all molecule data and all numerical
parameters are unchanged. There is no required-label or inherited-label
kernel premise. Intermediate auxiliary names are NOT claimed unchanged.

This specializes the terminal-anchoring argument developed for the
Section-15 exceptional sequence to the existing regular sequence engine;
it does not duplicate or replace that engine. A coherent source quotient,
weight transport and the summation identity are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588

open Boltzmann.Molecule
noncomputable section
open Classical

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)

/-- An actual occurrence in the terminal piece anchors its pushout owner. -/
def TerminalAnchored (owner : Equation588PushoutLine sequence) : Prop :=
  ∃ line : (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line,
    equation588PushoutLineMk sequence ⟨equation587TerminalPositiveLayer ell, line⟩ = owner

/-- Original labels are injective on the anchored owners because the
terminal piece's literal particle labeling is an embedding. -/
theorem terminalAnchored_label_injective
    {first second : Equation588PushoutLine sequence}
    (firstAnchored : TerminalAnchored sequence first)
    (secondAnchored : TerminalAnchored sequence second)
    (same : equation588PushoutLineLabel sequence first =
      equation588PushoutLineLabel sequence second) : first = second := by
  obtain ⟨firstLine, firstOwner⟩ := firstAnchored
  obtain ⟨secondLine, secondOwner⟩ := secondAnchored
  rw [← firstOwner, ← secondOwner] at same
  have sameLine := (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels.injective same
  change firstLine = secondLine at sameLine
  subst secondLine
  exact firstOwner.symm.trans secondOwner

/-- Keep terminal names and freshen only the other genuine pushout owners. -/
def terminalLabel (owner : Equation588PushoutLine sequence) : ℕ :=
  if TerminalAnchored sequence owner then equation588PushoutLineLabel sequence owner
  else equation588TaggedLineLabelBound sequence + 1 +
    (Fintype.equivFin (Equation588PushoutLine sequence) owner).val

theorem terminalLabel_of_anchored
    {owner : Equation588PushoutLine sequence} (anchored : TerminalAnchored sequence owner) :
    terminalLabel sequence owner = equation588PushoutLineLabel sequence owner := by
  rw [terminalLabel, ite_eq_left anchored]

theorem terminalLabel_le_bound_of_anchored
    {owner : Equation588PushoutLine sequence} (anchored : TerminalAnchored sequence owner) :
    terminalLabel sequence owner ≤ equation588TaggedLineLabelBound sequence := by
  rw [terminalLabel_of_anchored sequence anchored]
  obtain ⟨line, rfl⟩ := anchored
  exact equation588TaggedLineLabel_le_bound sequence _

theorem bound_lt_terminalLabel_of_not_anchored
    {owner : Equation588PushoutLine sequence} (unanchored : ¬ TerminalAnchored sequence owner) :
    equation588TaggedLineLabelBound sequence < terminalLabel sequence owner := by
  rw [terminalLabel, ite_eq_right unanchored]
  omega

/-- The global embedding is constructed, not assumed as a label kernel. -/
theorem terminalLabel_injective : Function.Injective (terminalLabel sequence) := by
  intro first second same
  by_cases firstAnchored : TerminalAnchored sequence first
  · by_cases secondAnchored : TerminalAnchored sequence second
    · apply terminalAnchored_label_injective sequence firstAnchored secondAnchored
      simpa only [terminalLabel, ite_eq_left firstAnchored, ite_eq_left secondAnchored] using same
    · have le := terminalLabel_le_bound_of_anchored sequence firstAnchored
      have gt := bound_lt_terminalLabel_of_not_anchored sequence secondAnchored
      omega
  · by_cases secondAnchored : TerminalAnchored sequence second
    · have gt := bound_lt_terminalLabel_of_not_anchored sequence firstAnchored
      have le := terminalLabel_le_bound_of_anchored sequence secondAnchored
      omega
    · simp only [terminalLabel, ite_eq_right firstAnchored, ite_eq_right secondAnchored] at same
      apply (Fintype.equivFin (Equation588PushoutLine sequence)).injective
      apply Fin.ext
      omega

def terminalLabelEmbedding : Equation588PushoutLine sequence ↪ ℕ :=
  ⟨terminalLabel sequence, terminalLabel_injective sequence⟩

/-- Transfer the explicit owner embedding to the SAME implemented raw lines. -/
def candidateLineLabeling : LineLabeling (equation588CandidateRawIncidence sequence) ℕ where
  toEmbedding := (equation588PushoutLineEquivIdentity sequence).symm.toEmbedding.trans
    (terminalLabelEmbedding sequence)

theorem candidateLineLabeling_owner (owner : Equation588PushoutLine sequence) :
    candidateLineLabeling sequence (equation588PushoutLineEquivIdentity sequence owner) =
      terminalLabel sequence owner := by
  change terminalLabel sequence ((equation588PushoutLineEquivIdentity sequence).symm
    (equation588PushoutLineEquivIdentity sequence owner)) = _
  rw [Equiv.symm_apply_apply]

/-- Every terminal particle keeps its original physical label, not merely
its membership in a root set of the same cardinality. -/
theorem candidateLineLabeling_terminal
    (line : (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line) :
    candidateLineLabeling sequence
      (equation588PushoutLineEquivIdentity sequence
        (equation588PushoutLineMk sequence ⟨equation587TerminalPositiveLayer ell, line⟩)) =
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels line := by
  rw [candidateLineLabeling_owner]
  exact terminalLabel_of_anchored sequence ⟨line, rfl⟩

/-- The actual native glued candidate with a kernel-free labeling. -/
def candidate : LabeledMolecule where
  data := equation588CandidateMoleculeData sequence
  wellFormed := equation588CandidateMoleculeData_wellFormed sequence
  labels := candidateLineLabeling sequence

theorem candidate_data : (candidate sequence).data = equation588CandidateMoleculeData sequence := rfl

/-- The terminal root equivalence retains its literal source label. -/
theorem candidate_terminalRoot_label
    (root : RootLine (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.layers) :
    (candidate sequence).labels
      (equation588TerminalRootLineEquivCandidateRootLines sequence root).1 =
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels root.1 :=
  candidateLineLabeling_terminal sequence root.1

/-- The newly labeled native candidate lies over the SAME literal terminal
root finset, including the empty-root case. -/
theorem candidate_rootLabelSet :
    (candidate sequence).labels.rootLabelSet (candidate sequence).data.layers = H := by
  ext label
  constructor
  · intro present
    obtain ⟨line, root, same⟩ :=
      ((candidate sequence).labels.mem_rootLabelSet (candidate sequence).data.layers label).mp present
    let targetRoot : {rawLine : (equation588CandidateRawIncidence sequence).Line //
        rawLine ∈ (equation588CandidateLayerData sequence).rootLines} :=
      ⟨line, ((equation588CandidateLayerData sequence).mem_rootLines line).mpr root⟩
    let sourceRoot := (equation588TerminalRootLineEquivCandidateRootLines sequence).symm targetRoot
    have name := congrArg Subtype.val
      ((equation588TerminalRootLineEquivCandidateRootLines sequence).apply_symm_apply targetRoot)
    have preserved := candidate_terminalRoot_label sequence sourceRoot
    rw [name] at preserved
    have sourceLabel := preserved.symm.trans same
    rw [← sequence.terminalPiece_rootLabelSet_eq]
    exact ((sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels.mem_rootLabelSet
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.layers label).mpr
        ⟨sourceRoot.1, sourceRoot.2, sourceLabel⟩
  · intro present
    rw [← sequence.terminalPiece_rootLabelSet_eq] at present
    obtain ⟨line, root, same⟩ :=
      ((sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels.mem_rootLabelSet
        (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.layers label).mp present
    let targetRoot := equation588TerminalRootLineEquivCandidateRootLines sequence ⟨line, root⟩
    apply ((candidate sequence).labels.mem_rootLabelSet (candidate sequence).data.layers label).mpr
    refine ⟨targetRoot.1, ?_, ?_⟩
    · exact ((equation588CandidateLayerData sequence).mem_rootLines targetRoot.1).mp targetRoot.2
    · exact (candidate_terminalRoot_label sequence ⟨line, root⟩).trans same

/-- The full-domain condition is preserved by the original native slots. -/
theorem candidate_isFull
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull) :
    (candidate sequence).data.IsFull :=
  toy_equation588Candidate_isFull sequence full

/-- When the original inherited labels happen to be globally injective,
the new construction is Definition-3.3 equivalent to the original one.
Only root labels are compared; lower auxiliary names need not agree. -/
def candidateIsoOfInheritedKernel (kernel : Equation588InheritedLabelKernelExact sequence) :
    LabeledMoleculeIso (candidate sequence) (equation588CandidateLabeledMolecule sequence kernel) where
  dataIso := MoleculeDataIso.refl (equation588CandidateMoleculeData sequence)
  rootLabel_map line root := by
    obtain ⟨terminalRoot, rootName⟩ :=
      (equation588TerminalRootLineEquivCandidateRootLines sequence).surjective
        ⟨line, ((equation588CandidateLayerData sequence).mem_rootLines line).mpr root⟩
    have lineName : equation588PieceLineToCandidateRaw sequence
        (equation587TerminalPositiveLayer ell) terminalRoot.1 = line :=
      congrArg Subtype.val rootName
    change equation588CandidateLineLabeling sequence kernel line = candidateLineLabeling sequence line
    rw [← lineName]
    simp only [equation588PieceLineToCandidateRaw, equation588CandidateLineLabeling_mk,
      candidateLineLabeling_terminal, equation588TaggedLineLabel]

/-- All exact Definition-3.20 clauses follow from the source pregluing,
original root caps and original first-piece forest. No label kernel is
required because these are properties of the unchanged native data. -/
theorem candidate_exactF
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (caps : ∀ piece : PositiveCumulantLayerIndex ell.1,
      (data.roots (equation587CurrentRootIndex piece)).card ≤ parameters.A piece.1)
    (forest : (data.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
      (data.pieces (equation588FirstPositiveLayer ell)).1.wellFormed) :
    MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
      (candidate data.toEquation587ExactRegularRepresentativeSequence) := by
  let source := data.toEquation587ExactRegularRepresentativeSequence
  refine ⟨rfl, rfl,
    equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan source,
    ?_, ?_, ?_, ?_⟩
  · exact (equation588Candidate_allExactClauseA_iff source).mpr
      ⟨caps, equation588Candidate_exactLayerClusterRecollisionNumber_le source⟩
  · exact equation588Candidate_definition320ClauseBAt source
  · exact (equation588Candidate_exactDefinition320ClauseC_iff source).mpr forest
  · exact equation588Candidate_definition320ClauseDAt data

end
end Boltzmann.HardSphere.Section5Equation588
