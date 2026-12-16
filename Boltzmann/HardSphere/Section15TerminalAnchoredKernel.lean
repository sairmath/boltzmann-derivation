module

public import Boltzmann.HardSphere.Section15TerminalAnchoredSequence

/-!
# The constructed exceptional sequence has the exact real label kernel

Source: the unlabeled lower-class convention and actual interface merge
preceding (5.88). Renaming the auxiliary lower pieces must not replace
the gluing relation by equality of arbitrary natural labels. Here the
new interface is first proved to be the original interface on the SAME
particle occurrences. Consequently the generated quotients are explicitly
equivalent. The constructed new labels have the exact inherited kernel
because their original pushout labeling was proved injective.

No required-label or future-label-continuity condition is assumed. The
terminal physical names stay fixed. This resolves the structural kernel
obligation after explicit lower-boundary reindexing, not its integral or
summation-index transport.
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

/-- Relabeling preserves every literal adjacent-interface generator. -/
theorem terminalAnchoredSequence_interfaceStep_iff (first second : sequence.TaggedLine) :
    sequence.terminalAnchoredSequence.LineInterfaceStep first second ↔
      sequence.LineInterfaceStep first second := by
  constructor
  · rintro ⟨current, next, adjacent, line, firstEq, secondEq⟩
    refine ⟨current, next, adjacent, line, firstEq, ?_⟩
    change second = (⟨next,
      (sequence.terminalAnchoredSequence.interfaceLineEquiv current next adjacent line).1⟩ :
        sequence.TaggedLine) at secondEq
    rw [sequence.terminalAnchoredSequence_interfaceLineEquiv] at secondEq
    exact secondEq
  · rintro ⟨current, next, adjacent, line, firstEq, secondEq⟩
    refine ⟨current, next, adjacent, line, firstEq, ?_⟩
    change second = (⟨next,
      (sequence.terminalAnchoredSequence.interfaceLineEquiv current next adjacent line).1⟩ :
        sequence.TaggedLine)
    rw [sequence.terminalAnchoredSequence_interfaceLineEquiv]
    exact secondEq

/-- The complete generated relation, not just one interface, is unchanged. -/
theorem terminalAnchoredSequence_lineEqv_iff (first second : sequence.TaggedLine) :
    Relation.EqvGen sequence.terminalAnchoredSequence.LineInterfaceStep first second ↔
      Relation.EqvGen sequence.LineInterfaceStep first second := by
  constructor
  · intro same
    exact Relation.EqvGen.mono
      (fun a b step => (sequence.terminalAnchoredSequence_interfaceStep_iff a b).mp step) first second same
  · intro same
    exact Relation.EqvGen.mono
      (fun a b step => (sequence.terminalAnchoredSequence_interfaceStep_iff a b).mpr step) first second same

/-- A constructive equivalence of the real old and relabeled pushouts. -/
def terminalAnchoredPushoutEquiv : sequence.terminalAnchoredSequence.PushoutLine ≃ sequence.PushoutLine :=
  Quotient.congr (Equiv.refl _) (sequence.terminalAnchoredSequence_lineEqv_iff)

theorem terminalAnchoredPushoutEquiv_mk (line : sequence.TaggedLine) :
    sequence.terminalAnchoredPushoutEquiv
      (sequence.terminalAnchoredSequence.pushoutLineMk line) = sequence.pushoutLineMk line := rfl

/-- Equal NEW names imply an actual adjacent-interface chain; the implication
is proved rather than inserted as a source-sequence premise. -/
theorem terminalAnchoredSequence_labelKernel (first second : sequence.TaggedLine)
    (same : sequence.terminalAnchoredSequence.taggedLineLabel first =
      sequence.terminalAnchoredSequence.taggedLineLabel second) :
    Relation.EqvGen sequence.terminalAnchoredSequence.LineInterfaceStep first second := by
  apply (sequence.terminalAnchoredSequence_lineEqv_iff first second).mpr
  apply (sequence.pushoutLineMk_eq_iff first second).mp
  apply sequence.terminalAnchoredLabel_injective
  exact same

/-- The existing structural engine's precise inherited-kernel requirement
is discharged for this actual constructed exceptional sequence. -/
theorem terminalAnchoredSequence_inheritedLabelKernel :
    Section15StructuralEngine.Equation588InheritedLabelKernelExact sequence.terminalAnchoredSequence := by
  intro first second same
  exact sequence.terminalAnchoredSequence_labelKernel first second same

/-- The inherited labels on the NEW real quotient are an actual injection. -/
theorem terminalAnchoredSequence_pushoutLineLabel_injective :
    Function.Injective sequence.terminalAnchoredSequence.pushoutLineLabel := by
  intro first second same
  induction first using Quotient.inductionOn with
  | h first =>
    induction second using Quotient.inductionOn with
    | h second =>
      exact Quotient.sound (sequence.terminalAnchoredSequence_labelKernel first second same)

end
end Boltzmann.HardSphere.Section15StructuralSequence
