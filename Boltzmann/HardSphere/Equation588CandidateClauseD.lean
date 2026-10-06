module

public import Boltzmann.HardSphere.Equation588CandidateClauseB
public import Boltzmann.HardSphere.Equation588ExactRegularPregluingData
public import Boltzmann.HardSphere.Equation588CandidateInitialLinkGraphEquiv

/-!
# Root descent for every equation-(5.88) candidate layer

Source: Definition 3.20(1d), printed pages 31--32; Definition 5.14 and
Remark 5.15; and the initial-link support convention after equation (5.88),
printed page 58, in the locked arXiv:2408.07818v3 paper.

Exact adjacent-interface line equalities turn the source label-level root
descent into candidate crossing-line descent.  The proof retains the
distinct other-root alternative, connection to a preceding crossing line,
and membership in the preceding crossing set.  At the bottom, the supplied
exact pregluing support identity identifies H_0 with initial-link lines.
No label-kernel or forest premise is needed for this clause.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

theorem equation588PieceLineToCandidateRaw_interface_eq
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (line : RootLine (sequence.pieces current).1.data.layers) :
    equation588PieceLineToCandidateRaw sequence current line.1 =
      equation588PieceLineToCandidateRaw sequence next
        (sequence.interfaceLineEquiv current next hnext line).1 := by
  exact congrArg (equation588PushoutLineEquivIdentity sequence)
    (equation588PushoutLineMk_interface_eq sequence current next hnext line)

theorem equation588PieceLine_mem_previousCandidateCrossing
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (line : (sequence.pieces next).1.data.incidence.Line)
    (hline : line ∈ (sequence.pieces next).1.labels.linesLabeledBy
      (sequence.roots (equation587PreviousRootIndex next))) :
    equation588PieceLineToCandidateRaw sequence next line ∈
      (equation588CandidateLayerData sequence).linesCrossingAt
        (equation588CandidatePieceLayer (ell := ell) current) := by
  have hcurrent : line ∈ (sequence.pieces next).1.labels.linesLabeledBy
      (sequence.roots (equation587CurrentRootIndex current)) := by
    rw [equation587CurrentRootIndex_eq_previousRootIndex_of_succ
      current next hnext]
    exact hline
  let previousRoot := (sequence.interfaceLineEquiv current next hnext).symm
    ⟨line, hcurrent⟩
  have hname : equation588PieceLineToCandidateRaw sequence current previousRoot.1 =
      equation588PieceLineToCandidateRaw sequence next line := by
    rw [equation588PieceLineToCandidateRaw_interface_eq
      sequence current next hnext previousRoot]
    exact congrArg (equation588PieceLineToCandidateRaw sequence next)
      (congrArg Subtype.val
        ((sequence.interfaceLineEquiv current next hnext).apply_symm_apply
          ⟨line, hcurrent⟩))
  rw [← hname]
  exact (equation588RootLineEquivCandidateLinesCrossingAt
    sequence current previousRoot).2

theorem equation588Candidate_definition320ClauseDAbove_piece
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1) :
    (equation588CandidateMoleculeData sequence).Definition320ClauseDAbove
      (equation588CandidatePieceLayer (ell := ell) next)
      (equation588CandidatePieceLayer (ell := ell) current) := by
  refine ⟨hnext, ?_⟩
  intro candidateLine hcandidateLine
  let sourceRoot := (equation588RootLineEquivCandidateLinesCrossingAt
    sequence next).symm ⟨candidateLine, hcandidateLine⟩
  have hsourceName : equation588PieceLineToCandidateRaw sequence next sourceRoot.1 =
      candidateLine := congrArg Subtype.val
    ((equation588RootLineEquivCandidateLinesCrossingAt
      sequence next).apply_symm_apply ⟨candidateLine, hcandidateLine⟩)
  have hdescends :=
    (definition514RootDescendsInto_iff_remark515
      (sequence.pieces next).1.data
      ((sequence.pieces next).1.labels.linesLabeledBy
        (sequence.roots (equation587PreviousRootIndex next)))).mp
      (sequence.rootDescends next).2
  have hsourceRoot : sourceRoot.1 ∈ (sequence.pieces next).1.data.layers.rootLines :=
    ((sequence.pieces next).1.data.layers.mem_rootLines sourceRoot.1).2 sourceRoot.2
  rcases hdescends sourceRoot.1 hsourceRoot with hother | hprevious | hself
  · rcases hother with ⟨otherRoot, hotherRoot, hne, hconnected⟩
    left
    refine ⟨equation588PieceLineToCandidateRaw sequence next otherRoot, ?_, ?_, ?_⟩
    · exact (equation588RootLineEquivCandidateLinesCrossingAt sequence next
        ⟨otherRoot, ((sequence.pieces next).1.data.layers.mem_rootLines
          otherRoot).1 hotherRoot⟩).2
    · rw [← hsourceName]
      exact fun heq => hne
        (equation588PieceLineToCandidateRaw_injective sequence next heq)
    · rw [← hsourceName]
      apply (equation588LinesConnectedVia_iff
        sequence next sourceRoot.1 otherRoot).2
      rwa [definition57320_atomsAt_top_eq_atomFinset
        (equation588Piece_singleLayerAt sequence next)]
  · rcases hprevious with ⟨previousLine, hpreviousLine, hconnected⟩
    right
    left
    refine ⟨equation588PieceLineToCandidateRaw sequence next previousLine,
      equation588PieceLine_mem_previousCandidateCrossing
        sequence current next hnext previousLine hpreviousLine, ?_⟩
    rw [← hsourceName]
    apply (equation588LinesConnectedVia_iff
      sequence next sourceRoot.1 previousLine).2
    rwa [definition57320_atomsAt_top_eq_atomFinset
      (equation588Piece_singleLayerAt sequence next)]
  · right
    right
    rw [← hsourceName]
    exact equation588PieceLine_mem_previousCandidateCrossing
      sequence current next hnext sourceRoot.1 hself

theorem equation588Candidate_definition320ClauseDAt_of_ne_bottom
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell)))
    (hbottom : layer ≠ (equation588CandidateLayerBounds (ell := ell)).bottom) :
    (equation588CandidateMoleculeData sequence).Definition320ClauseDAt
      (equation588CandidateMoleculeData_wellFormed sequence) layer := by
  unfold MoleculeData.Definition320ClauseDAt
  change if layer = (equation588CandidateLayerBounds (ell := ell)).bottom then
    (equation588CandidateMoleculeData sequence).Definition320ClauseDBottom
      (equation588CandidateMoleculeData_wellFormed sequence)
    else ∃ previous : AtomLayer (equation588CandidateLayerBounds (ell := ell)),
      (equation588CandidateMoleculeData sequence).Definition320ClauseDAbove
        layer previous
  rw [ite_eq_right hbottom]
  let next := (equation588PieceIndexEquivCandidateLayer (ell := ell)).symm layer
  have hnextName : equation588CandidatePieceLayer (ell := ell) next = layer :=
    (equation588PieceIndexEquivCandidateLayer (ell := ell)).apply_symm_apply layer
  have hnextLower : 1 < next.1 := by
    have hmin := (Finset.mem_Icc.mp next.2).1
    have hneq : next.1 ≠ 1 := by
      intro heq
      apply hbottom
      rw [← hnextName]
      exact Subtype.ext heq
    omega
  let current : PositiveCumulantLayerIndex ell.1 :=
    ⟨next.1 - 1, Finset.mem_Icc.mpr ⟨by omega, by
      have hmax := (Finset.mem_Icc.mp next.2).2
      omega⟩⟩
  refine ⟨equation588CandidatePieceLayer (ell := ell) current, ?_⟩
  rw [← hnextName]
  exact equation588Candidate_definition320ClauseDAbove_piece
    sequence current next (by dsimp [current]; omega)

theorem equation588CandidateFirstPieceLayer_eq_bottom :
    equation588CandidatePieceLayer (ell := ell)
        (equation588FirstPositiveLayer ell) =
      (equation588CandidateLayerBounds (ell := ell)).bottom := rfl

theorem equation588Candidate_definition320ClauseDBottom
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    (equation588CandidateMoleculeData
      data.toEquation587ExactRegularRepresentativeSequence).Definition320ClauseDBottom
      (equation588CandidateMoleculeData_wellFormed
        data.toEquation587ExactRegularRepresentativeSequence) := by
  let sequence := data.toEquation587ExactRegularRepresentativeSequence
  let first := equation588FirstPositiveLayer ell
  change (equation588CandidateMoleculeData sequence).Definition320ClauseDBottom
    (equation588CandidateMoleculeData_wellFormed sequence)
  intro candidateLine hcandidateLine
  let sourceRoot := (equation588RootLineEquivCandidateLinesCrossingAt
    sequence first).symm ⟨candidateLine, hcandidateLine⟩
  have hsourceName : equation588PieceLineToCandidateRaw sequence first sourceRoot.1 =
      candidateLine := congrArg Subtype.val
    ((equation588RootLineEquivCandidateLinesCrossingAt
      sequence first).apply_symm_apply ⟨candidateLine, hcandidateLine⟩)
  have hdescends : Definition514Remark515Form (sequence.pieces first).1.data
      (linesWithInitialLink (sequence.pieces first).1) :=
    (definition514RootDescendsInto_iff_remark515 _ _).mp
      data.firstPiece_rootDescendsIntoInitialLinks
  have hsourceRoot : sourceRoot.1 ∈ (sequence.pieces first).1.data.layers.rootLines :=
    ((sequence.pieces first).1.data.layers.mem_rootLines sourceRoot.1).2 sourceRoot.2
  rcases hdescends sourceRoot.1 hsourceRoot with hother | hlinked | hself
  · rcases hother with ⟨otherRoot, hotherRoot, hne, hconnected⟩
    left
    refine ⟨equation588PieceLineToCandidateRaw sequence first otherRoot, ?_, ?_, ?_⟩
    · exact (equation588RootLineEquivCandidateLinesCrossingAt sequence first
        ⟨otherRoot, ((sequence.pieces first).1.data.layers.mem_rootLines
          otherRoot).1 hotherRoot⟩).2
    · rw [← hsourceName]
      exact fun heq => hne
        (equation588PieceLineToCandidateRaw_injective sequence first heq)
    · rw [← hsourceName]
      apply (equation588LinesConnectedVia_iff
        sequence first sourceRoot.1 otherRoot).2
      rwa [definition57320_atomsAt_top_eq_atomFinset
        (equation588Piece_singleLayerAt sequence first)]
  · rcases hlinked with ⟨linkedLine, hlinkedLine, hconnected⟩
    right
    left
    refine ⟨equation588PieceLineToCandidateRaw sequence first linkedLine, ?_, ?_⟩
    · exact (equation588Candidate_lineHasInitialLink_iff sequence linkedLine).2
        ((mem_linesWithInitialLink (sequence.pieces first).1 linkedLine).1 hlinkedLine)
    · rw [← hsourceName]
      apply (equation588LinesConnectedVia_iff
        sequence first sourceRoot.1 linkedLine).2
      rwa [definition57320_atomsAt_top_eq_atomFinset
        (equation588Piece_singleLayerAt sequence first)]
  · right
    right
    rw [← hsourceName]
    exact (equation588Candidate_lineHasInitialLink_iff sequence sourceRoot.1).2
      ((mem_linesWithInitialLink (sequence.pieces first).1 sourceRoot.1).1 hself)

theorem equation588Candidate_definition320ClauseDAt
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (layer : AtomLayer (equation588CandidateLayerBounds (ell := ell))) :
    (equation588CandidateMoleculeData
      data.toEquation587ExactRegularRepresentativeSequence).Definition320ClauseDAt
      (equation588CandidateMoleculeData_wellFormed
        data.toEquation587ExactRegularRepresentativeSequence) layer := by
  by_cases hbottom : layer = (equation588CandidateLayerBounds (ell := ell)).bottom
  · subst layer
    change (equation588CandidateMoleculeData
      data.toEquation587ExactRegularRepresentativeSequence).Definition320ClauseDAt
      (equation588CandidateMoleculeData_wellFormed
        data.toEquation587ExactRegularRepresentativeSequence)
      (equation588CandidateMoleculeData
        data.toEquation587ExactRegularRepresentativeSequence).layers.bounds.bottom
    unfold MoleculeData.Definition320ClauseDAt
    rw [ite_eq_left rfl]
    exact equation588Candidate_definition320ClauseDBottom data
  · exact equation588Candidate_definition320ClauseDAt_of_ne_bottom
      data.toEquation587ExactRegularRepresentativeSequence layer hbottom

end

end Boltzmann.HardSphere
