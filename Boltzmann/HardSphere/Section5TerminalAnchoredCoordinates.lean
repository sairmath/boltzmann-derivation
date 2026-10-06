module

public import Boltzmann.HardSphere.Section5TerminalAnchoredSourceStep

/-!
# Coherent boundary coordinates for the actual terminal-anchored sequence

The outgoing and incoming maps agree along the ORIGINAL actual interface
line matching. Terminal coordinates retain the original H pointwise.
These are derived coordinate identities, not alignment hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5TerminalAnchoredCoordinates
open Classical Boltzmann.Molecule MeasureTheory
open Section5TerminalAnchoredRegularSequence Section5TerminalAnchoredSourceStep
noncomputable section

private def rootNames (M : LabeledMolecule) (Q : Finset ℕ)
    (roots : M.labels.rootLabelSet M.data.layers = Q) :
    RootLine M.data.layers ≃ {label : ℕ // label ∈ Q} :=
  (LineLabeling.rootLineEquivRootLabelSet M).trans
    (Equiv.subtypeEquivRight (fun label => by rw [roots]))

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)

/-- The actual current-root pullback preserves the original product volume. -/
theorem rootCoordinates_preserving (piece : PositiveCumulantLayerIndex ell.1) (d : ℕ) :
    MeasurePreserving (rootCoordinates sequence piece (d := d)) volume volume := by
  let index := Section5MarkedCoordinateRelabeling.rootLabelEquiv
    (sequence.pieces piece).1 ((anchoredSequence sequence).pieces piece).1.labels
    (sequence.roots (equation587CurrentRootIndex piece))
    ((anchoredSequence sequence).roots (equation587CurrentRootIndex piece))
    (sequence.piece_rootLabelSet_eq piece) ((anchoredSequence sequence).piece_rootLabelSet_eq piece)
  let chart := MeasurableEquiv.piCongrLeft
    (fun _ : {label : ℕ // label ∈ sequence.roots (equation587CurrentRootIndex piece)} => PhasePoint d) index.symm
  have preserving : MeasurePreserving chart volume volume :=
    volume_measurePreserving_piCongrLeft _ index.symm
  convert preserving using 1
  funext phases label
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : {label : ℕ // label ∈ sequence.roots (equation587CurrentRootIndex piece)} => PhasePoint d)
    index.symm phases (index label)
  rw [Equiv.symm_apply_apply] at read
  exact read.symm

/-- The SAME actual interface identifies the next previous-H map with the
current outgoing map. Only subtype witnesses are changed at this boundary. -/
theorem previousCoordinates_adjacent
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    {d : ℕ}
    (phases : LabelConfiguration d ((anchoredSequence sequence).roots (equation587CurrentRootIndex current)))
    (label : {label : ℕ // label ∈ sequence.roots (equation587PreviousRootIndex next)}) :
    previousCoordinates sequence next
        (fun name => phases ⟨name.1, by
          rw [equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent]
          exact name.2⟩) label =
      rootCoordinates sequence current phases ⟨label.1, by
        rw [equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent]
        exact label.2⟩ := by
  let oldNames := rootNames (sequence.pieces current).1
    (sequence.roots (equation587CurrentRootIndex current)) (sequence.piece_rootLabelSet_eq current)
  let oldLabel : {label : ℕ // label ∈ sequence.roots (equation587CurrentRootIndex current)} :=
    ⟨label.1, by
      rw [equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent]
      exact label.2⟩
  let line := oldNames.symm oldLabel
  let matched := sequence.interfaceLineEquiv current next adjacent line
  let selected := ((sequence.pieces next).1.labels.linesLabeledByEquiv
    (sequence.roots (equation587PreviousRootIndex next)) (sequence.previousRoot_subset_labelSet next)).symm label
  have lineLabel : (sequence.pieces current).1.labels line.1 = label.1 :=
    congrArg Subtype.val (oldNames.apply_symm_apply oldLabel)
  have matchedLabel : (sequence.pieces next).1.labels matched.1 = label.1 :=
    (sequence.interfaceLineEquiv_label current next adjacent line).trans lineLabel
  have sameLine : selected.1 = matched.1 :=
    (sequence.pieces next).1.labels.injective
      (((sequence.pieces next).1.labels.linesLabeledByEquiv_symm_label
        (sequence.roots (equation587PreviousRootIndex next))
        (sequence.previousRoot_subset_labelSet next) label).trans matchedLabel.symm)
  change phases ⟨((anchoredSequence sequence).pieces next).1.labels selected.1, _⟩ =
    phases ⟨((anchoredSequence sequence).pieces current).1.labels line.1, _⟩
  apply congrArg phases
  apply Subtype.ext
  change ((anchoredSequence sequence).pieces next).1.labels selected.1 =
    ((anchoredSequence sequence).pieces current).1.labels line.1
  rw [sameLine]
  exact ((Section15StructuralSequence.ofRegular sequence).terminalAnchoredPieceLabels_interface
    current next adjacent line).symm

private theorem terminalMember
    (source : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (label : {label : ℕ // label ∈ source.roots
      (equation587CurrentRootIndex (equation587TerminalPositiveLayer ell))}) : label.1 ∈ H := by
  have belongs := label.2
  change label.1 ∈ source.roots (equation587TerminalRootIndex ell) at belongs
  rwa [source.terminalRoot_eq] at belongs

/-- Terminal root transport is exactly the original H configuration. -/
theorem rootCoordinates_terminal {d : ℕ} (phases : LabelConfiguration d H) :
    rootCoordinates sequence (equation587TerminalPositiveLayer ell)
        (fun label => phases ⟨label.1, terminalMember (anchoredSequence sequence) label⟩) =
      fun label => phases ⟨label.1, terminalMember sequence label⟩ := by
  funext label
  let names := rootNames (sequence.pieces (equation587TerminalPositiveLayer ell)).1
    (sequence.roots (equation587CurrentRootIndex (equation587TerminalPositiveLayer ell)))
    (sequence.piece_rootLabelSet_eq (equation587TerminalPositiveLayer ell))
  change phases ⟨((anchoredSequence sequence).pieces (equation587TerminalPositiveLayer ell)).1.labels
      (names.symm label).1, _⟩ = phases ⟨label.1, _⟩
  apply congrArg phases
  apply Subtype.ext
  change ((anchoredSequence sequence).pieces (equation587TerminalPositiveLayer ell)).1.labels
    (names.symm label).1 = label.1
  rw [anchoredSequence_terminal_labels]
  exact congrArg Subtype.val (names.apply_symm_apply label)

/-- One actual configuration pullback for every boundary, including H0.
Positive boundaries use their outgoing roots; zero uses the first incoming
boundary. The adjacent compatibility theorem identifies both descriptions. -/
def boundaryCoordinates (index : CumulantLayerIndex ell.1) {d : ℕ} :
    LabelConfiguration d ((anchoredSequence sequence).roots index) →
      LabelConfiguration d (sequence.roots index) :=
  if positive : 1 ≤ index.1 then
    rootCoordinates sequence ⟨index.1, Finset.mem_Icc.mpr ⟨positive, (Finset.mem_Icc.mp index.2).2⟩⟩
  else
    let first := equation588FirstPositiveLayer ell
    have zero : index = equation587PreviousRootIndex first :=
      Subtype.ext (by change index.1 = 1 - 1; omega)
    fun phases label => previousCoordinates sequence first
      (fun name => phases ⟨name.1, by rw [zero]; exact name.2⟩)
      ⟨label.1, by rw [← zero]; exact label.2⟩

/-- At every actual outgoing boundary the unified map reads its root lines. -/
theorem boundaryCoordinates_current (piece : PositiveCumulantLayerIndex ell.1) {d : ℕ} :
    boundaryCoordinates sequence (equation587CurrentRootIndex piece) (d := d) =
      rootCoordinates sequence piece := by
  simp only [boundaryCoordinates, equation587CurrentRootIndex_value,
    dite_eq_left (Finset.mem_Icc.mp piece.2).1]

/-- Every next marked input reads EXACTLY the same boundary map as the
complete preceding integral, including the first H0 boundary. -/
theorem boundaryCoordinates_previous (piece : PositiveCumulantLayerIndex ell.1) {d : ℕ} :
    boundaryCoordinates sequence (equation587PreviousRootIndex piece) (d := d) =
      previousCoordinates sequence piece := by
  by_cases first : piece.1 = 1
  · have equal : piece = equation588FirstPositiveLayer ell := Subtype.ext first
    subst piece
    simp only [boundaryCoordinates, equation587PreviousRootIndex_value]
    change (if positive : 1 ≤ 0 then _ else _) = _
    rw [dite_eq_right (by omega)]
  · have positive : 1 ≤ piece.1 - 1 := by have lower := (Finset.mem_Icc.mp piece.2).1; omega
    let previous : PositiveCumulantLayerIndex ell.1 :=
      ⟨piece.1 - 1, Finset.mem_Icc.mpr ⟨positive,
        (Nat.sub_le piece.1 1).trans (Finset.mem_Icc.mp piece.2).2⟩⟩
    have adjacent : previous.1 + 1 = piece.1 := by
      have lower := (Finset.mem_Icc.mp piece.2).1
      change piece.1 - 1 + 1 = piece.1
      omega
    change boundaryCoordinates sequence (equation587CurrentRootIndex previous) = _
    rw [boundaryCoordinates_current]
    funext phases label
    exact (previousCoordinates_adjacent sequence previous piece adjacent phases label).symm

/-- Every intermediate configuration pullback preserves the original
product volume, including the initial boundary. -/
theorem boundaryCoordinates_preserving (index : CumulantLayerIndex ell.1) (d : ℕ) :
    MeasurePreserving (boundaryCoordinates sequence index (d := d)) volume volume := by
  by_cases positive : 1 ≤ index.1
  · let piece : PositiveCumulantLayerIndex ell.1 :=
      ⟨index.1, Finset.mem_Icc.mpr ⟨positive, (Finset.mem_Icc.mp index.2).2⟩⟩
    change MeasurePreserving (boundaryCoordinates sequence (equation587CurrentRootIndex piece)) _ _
    rw [boundaryCoordinates_current]
    exact rootCoordinates_preserving sequence piece d
  · have zero : index = equation587PreviousRootIndex (equation588FirstPositiveLayer ell) :=
      Subtype.ext (by change index.1 = 1 - 1; omega)
    subst index
    rw [boundaryCoordinates_previous]
    exact previousCoordinates_preserving sequence _ d

/-- The unified boundary family is the identity on the original terminal H. -/
theorem boundaryCoordinates_terminal {d : ℕ} (phases : LabelConfiguration d H) :
    boundaryCoordinates sequence (equation587TerminalRootIndex ell)
        (fun label => phases ⟨label.1, terminalMember (anchoredSequence sequence) label⟩) =
      fun label => phases ⟨label.1, terminalMember sequence label⟩ := by
  change boundaryCoordinates sequence
    (equation587CurrentRootIndex (equation587TerminalPositiveLayer ell)) _ = _
  rw [boundaryCoordinates_current]
  exact rootCoordinates_terminal sequence phases

end
end Boltzmann.HardSphere.Section5TerminalAnchoredCoordinates
