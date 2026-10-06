module

public import Boltzmann.HardSphere.Section15ExceptionalSequencePushout

/-!
# A genuine pushout labeling preserving EVERY actual terminal label

Source: the unlabeled-class convention immediately before (5.88),
Remark 3.4, and the exceptional terminal in (5.96)--(5.100), printed
pages 57--60 of arXiv:2408.07818v3. The actual terminal molecule must
retain all of its physical particle labels, not just its root labels.
Its occurrences embed in the real adjacent-interface pushout. Hence the
classes meeting that terminal have injective original labels. All other
classes can receive distinct names above every old label.

This construction has NO inherited-label-kernel premise. It never changes
the terminal particle names, identifies unrelated equal labels, or replaces
the generated line carrier. Lower auxiliary names may change explicitly.
Transport of their intermediate root indices, initial-link factors and
integrals remains a separate obligation; a molecular majorant does not
follow from this labeling construction alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralSequence
open Boltzmann.Molecule
noncomputable section
open Classical

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H)

/-- Each actual single-layer occurrence embeds in the real pushout,
even when unrelated occurrences elsewhere have equal old labels. -/
theorem pushoutLineMk_injective_at (k : PositiveCumulantLayerIndex ell.1) :
    Function.Injective (fun line : (sequence.pieces k).1.data.incidence.Line =>
      sequence.pushoutLineMk ⟨k, line⟩) := by
  intro first second same
  exact (sequence.pieces k).1.labels.injective (congrArg sequence.pushoutLineLabel same)

/-- A class is anchored precisely when it has an actual terminal occurrence. -/
def TerminalAnchored (owner : sequence.PushoutLine) : Prop :=
  ∃ line : (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line,
    sequence.pushoutLineMk ⟨equation587TerminalPositiveLayer ell, line⟩ = owner

/-- Only terminal occurrence is required for original-label injectivity. -/
theorem terminalAnchored_label_injective
    {first second : sequence.PushoutLine}
    (firstAnchored : sequence.TerminalAnchored first)
    (secondAnchored : sequence.TerminalAnchored second)
    (same : sequence.pushoutLineLabel first = sequence.pushoutLineLabel second) : first = second := by
  obtain ⟨firstLine, firstOwner⟩ := firstAnchored
  obtain ⟨secondLine, secondOwner⟩ := secondAnchored
  rw [← firstOwner, ← secondOwner] at same
  have sameLine := (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels.injective same
  change firstLine = secondLine at sameLine
  subst secondLine
  exact firstOwner.symm.trans secondOwner

/-- A bound on the actual finite collection of old source names. -/
def originalLabelBound : ℕ := (Finset.univ : Finset sequence.TaggedLine).sup sequence.taggedLineLabel

theorem taggedLineLabel_le_originalLabelBound (line : sequence.TaggedLine) :
    sequence.taggedLineLabel line ≤ sequence.originalLabelBound :=
  Finset.le_sup (f := sequence.taggedLineLabel) (Finset.mem_univ line)

/-- Keep all terminal classes unchanged, freshen only other real owners. -/
def terminalAnchoredLabel (owner : sequence.PushoutLine) : ℕ :=
  if sequence.TerminalAnchored owner then sequence.pushoutLineLabel owner
  else sequence.originalLabelBound + 1 + (Fintype.equivFin sequence.PushoutLine owner).val

theorem terminalAnchoredLabel_of_terminalAnchored
    {owner : sequence.PushoutLine} (anchored : sequence.TerminalAnchored owner) :
    sequence.terminalAnchoredLabel owner = sequence.pushoutLineLabel owner := by
  rw [terminalAnchoredLabel, ite_eq_left anchored]

theorem terminalAnchoredLabel_le_of_terminalAnchored
    {owner : sequence.PushoutLine} (anchored : sequence.TerminalAnchored owner) :
    sequence.terminalAnchoredLabel owner ≤ sequence.originalLabelBound := by
  rw [sequence.terminalAnchoredLabel_of_terminalAnchored anchored]
  obtain ⟨line, rfl⟩ := anchored
  exact sequence.taggedLineLabel_le_originalLabelBound _

theorem originalLabelBound_lt_terminalAnchoredLabel
    {owner : sequence.PushoutLine} (unanchored : ¬ sequence.TerminalAnchored owner) :
    sequence.originalLabelBound < sequence.terminalAnchoredLabel owner := by
  rw [terminalAnchoredLabel, ite_eq_right unanchored]
  omega

/-- Injectivity is proved directly; the old full/required label kernels
are NOT assumed. The actual terminal labels are the only anchors. -/
theorem terminalAnchoredLabel_injective : Function.Injective sequence.terminalAnchoredLabel := by
  intro first second same
  by_cases firstAnchored : sequence.TerminalAnchored first
  · by_cases secondAnchored : sequence.TerminalAnchored second
    · apply sequence.terminalAnchored_label_injective firstAnchored secondAnchored
      simpa only [terminalAnchoredLabel, ite_eq_left firstAnchored, ite_eq_left secondAnchored] using same
    · have le := sequence.terminalAnchoredLabel_le_of_terminalAnchored firstAnchored
      have gt := sequence.originalLabelBound_lt_terminalAnchoredLabel secondAnchored
      omega
  · by_cases secondAnchored : sequence.TerminalAnchored second
    · have gt := sequence.originalLabelBound_lt_terminalAnchoredLabel firstAnchored
      have le := sequence.terminalAnchoredLabel_le_of_terminalAnchored secondAnchored
      omega
    · simp only [terminalAnchoredLabel, ite_eq_right firstAnchored, ite_eq_right secondAnchored] at same
      apply (Fintype.equivFin sequence.PushoutLine).injective
      apply Fin.ext
      omega

def terminalAnchoredLabelEmbedding : sequence.PushoutLine ↪ ℕ :=
  ⟨sequence.terminalAnchoredLabel, sequence.terminalAnchoredLabel_injective⟩

/-- Restriction to each SAME piece, with original raw incidence untouched. -/
def terminalAnchoredPieceLabels (k : PositiveCumulantLayerIndex ell.1) :
    LineLabeling (sequence.pieces k).1.data.incidence ℕ where
  toEmbedding := ⟨fun line => sequence.terminalAnchoredLabel (sequence.pushoutLineMk ⟨k, line⟩),
    sequence.terminalAnchoredLabel_injective.comp (sequence.pushoutLineMk_injective_at k)⟩

/-- Every terminal physical label, including non-root participants of the
first bad component, is preserved literally. -/
theorem terminalAnchoredPieceLabels_terminal
    (line : (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line) :
    sequence.terminalAnchoredPieceLabels (equation587TerminalPositiveLayer ell) line =
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels line :=
  sequence.terminalAnchoredLabel_of_terminalAnchored ⟨line, rfl⟩

/-- The SAME actual adjacent line matching preserves the newly assigned
names, with no replacement matching chosen by cardinality. -/
theorem terminalAnchoredPieceLabels_interface
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (line : RootLine (sequence.pieces current).1.data.layers) :
    sequence.terminalAnchoredPieceLabels current line.1 =
      sequence.terminalAnchoredPieceLabels next
        (sequence.interfaceLineEquiv current next adjacent line).1 := by
  apply congrArg sequence.terminalAnchoredLabel
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨current, next, adjacent, line, rfl, rfl⟩)

end
end Boltzmann.HardSphere.Section15StructuralSequence
