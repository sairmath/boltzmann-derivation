module

public import Boltzmann.HardSphere.Section5InitialGainSourceDecoration
public import Boltzmann.Molecule.InitialGainRepresentative
public import Boltzmann.HardSphere.Equation588CandidateTerminalRootCap

/-!
# Actual corrected regularity of the native glued source

The native molecule satisfies all old exact cap, component, lifespan and
ordinary-edge forest conditions. At the bottom, retain the original full
previous-label root descent and transport its link-or-gain support. All
higher-layer root-descent clauses reuse the existing native proof unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainRecursiveSource
open Classical Boltzmann.Molecule
open Equation587OriginalRecursiveChoices (Sections)
noncomputable section

variable {parameters : Proposition325Parameters} (selectors : Sections parameters)
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (choice : SourceChoice selectors ell.1 H)

private theorem source_supported
    (line : ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line)
    (member : line ∈ ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledBy
      ((sequence selectors choice).roots (equation588ZeroRootIndex ell))) :
    (initialGain selectors choice).LineHasInitialSupport
      ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell)).1.wellFormed line := by
  let M := ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell)).1
  have labelMember : M.labels line ∈ (initialGain selectors choice).supportLabelSet M := by
    rw [initialGain_support_labels]
    exact (M.labels.mem_linesLabeledBy _ line).mp member
  rcases Finset.mem_union.mp labelMember with linked | gained
  · left
    obtain ⟨other, incident, same⟩ := (mem_initialLinkLabelSet M _).mp linked
    have equal : other = line := M.labels.injective same
    exact equal ▸ incident
  · right
    obtain ⟨edge, selected, same⟩ := Finset.mem_image.mp gained
    have equal : M.data.incidence.lineOfEdge edge.1 = line := M.labels.injective same
    change M.wellFormed.lineEndWellFormed.bottomEndOf line ∈ (initialGain selectors choice).ends
    rw [← equal, M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge]
    exact selected

private theorem candidate_supported
    (line : ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Line)
    (member : line ∈ ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledBy
      ((sequence selectors choice).roots (equation588ZeroRootIndex ell))) :
    (equation588CandidateInitialGainSet (sequence selectors choice) (initialGain selectors choice)).LineHasInitialSupport
      (equation588CandidateMoleculeData_wellFormed (sequence selectors choice))
      (equation588PieceLineToCandidateRaw (sequence selectors choice) (equation588FirstPositiveLayer ell) line) := by
  let source := ((sequence selectors choice).pieces (equation588FirstPositiveLayer ell)).1
  let target := equation588CandidateMoleculeData_wellFormed (sequence selectors choice)
  rcases source_supported selectors choice line member with linked | gained
  · exact Or.inl ((equation588Candidate_lineHasInitialLink_iff (sequence selectors choice) line).2 linked)
  · right
    have equal : equation588FirstPieceBottomEndToCandidateRaw (sequence selectors choice)
        (source.wellFormed.lineEndWellFormed.bottomEndOf line) =
        target.lineEndWellFormed.bottomEndOf
          (equation588PieceLineToCandidateRaw (sequence selectors choice) (equation588FirstPositiveLayer ell) line) := by
      apply target.lineEndWellFormed.lineEquivBottomEnd.symm.injective
      change (equation588CandidateRawIncidence (sequence selectors choice)).lineOfEdge
        (equation588FirstPieceBottomEndToCandidateRaw (sequence selectors choice)
          (source.wellFormed.lineEndWellFormed.bottomEndOf line)).1 = _
      rw [equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge,
        source.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
      exact (target.lineEndWellFormed.lineOfEdge_bottomEndOf _).symm
    exact Finset.mem_map.mpr ⟨source.wellFormed.lineEndWellFormed.bottomEndOf line, gained, equal⟩

private theorem candidate_bottom :
    (equation588CandidateInitialGainSet (sequence selectors choice) (initialGain selectors choice)).Definition320ClauseDBottom
      (equation588CandidateMoleculeData_wellFormed (sequence selectors choice)) := by
  let sequence := sequence selectors choice
  let first := equation588FirstPositiveLayer ell
  intro candidateLine hcandidateLine
  let sourceRoot := (equation588RootLineEquivCandidateLinesCrossingAt
    sequence first).symm ⟨candidateLine, hcandidateLine⟩
  have hsourceName : equation588PieceLineToCandidateRaw sequence first sourceRoot.1 =
      candidateLine := congrArg Subtype.val
    ((equation588RootLineEquivCandidateLinesCrossingAt
      sequence first).apply_symm_apply ⟨candidateLine, hcandidateLine⟩)
  have hdescends := (definition514RootDescendsInto_iff_remark515 _ _).mp
    (sequence.rootDescends first).2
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
    · exact candidate_supported selectors choice linkedLine hlinkedLine
    · rw [← hsourceName]
      apply (equation588LinesConnectedVia_iff
        sequence first sourceRoot.1 linkedLine).2
      rwa [definition57320_atomsAt_top_eq_atomFinset
        (equation588Piece_singleLayerAt sequence first)]
  · right
    right
    rw [← hsourceName]
    exact candidate_supported selectors choice sourceRoot.1 hself

/-- Every corrected finite source yields a genuine author-corrected exact
regular molecule, using the original terminal-anchored labeling and outer cap. -/
theorem decoratedCandidate_exactIsFRepresentative
    (terminalCap : H.card ≤ parameters.A ell.1) :
    (decoratedCandidate selectors choice).ExactIsFRepresentative (parameters.fParameters ell) := by
  let source := sequence selectors choice
  have initialForest : (source.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
      (source.pieces (equation588FirstPositiveLayer ell)).1.wellFormed :=
    (forest selectors choice).linkForest.bottomInitialLinkGraphIsForest_of_realizes _
      (forest_realizes selectors choice)
      (equation588Piece_singleLayerAt source (equation588FirstPositiveLayer ell)).1
  refine ⟨rfl, rfl, equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan source,
    ?_, ?_, ?_, ?_⟩
  · exact (equation588Candidate_allExactClauseA_iff_sourceRootCaps source).mpr
      (fun piece => equation587Sequence_allRootCaps_of_terminalCap source terminalCap
        (equation587CurrentRootIndex piece))
  · exact equation588Candidate_definition320ClauseBAt source
  · exact (equation588Candidate_exactDefinition320ClauseC_iff source).mpr initialForest
  · change ∀ layer : AtomLayer (equation588CandidateMoleculeData source).layers.bounds,
      (equation588CandidateInitialGainSet source (initialGain selectors choice)).Definition320ClauseDAt
        (equation588CandidateMoleculeData_wellFormed source) layer
    intro layer
    by_cases bottom : layer = (equation588CandidateMoleculeData source).layers.bounds.bottom
    · unfold InitialGainSet.Definition320ClauseDAt
      rw [ite_eq_left bottom]
      exact candidate_bottom selectors choice
    · have upper := equation588Candidate_definition320ClauseDAt_of_ne_bottom source layer bottom
      simpa only [InitialGainSet.Definition320ClauseDAt, MoleculeData.Definition320ClauseDAt,
        ite_eq_right bottom] using upper

end
end Boltzmann.HardSphere.Section5InitialGainRecursiveSource
