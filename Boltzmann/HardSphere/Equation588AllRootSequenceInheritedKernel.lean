module

public import Boltzmann.HardSphere.Equation588CandidateOccurringLineEquiv

/-!
# The full inherited-label kernel for an all-root representative sequence

For an actual equation-(5.87) representative sequence, suppose every line
of every selected piece is a root line. Every complete pushout owner then
has an actual terminal-piece occurrence: its greatest occurrence cannot
carry a root sentinel before the terminal piece, since the exact adjacent
interface would create a later occurrence. Literal terminal-piece label
injectivity consequently proves injectivity on the entire pushout.

Source: the complete same-label merging construction before (5.88), printed
pages 57--58 of the locked arXiv:2408.07818v3. The all-root condition is an
explicit sufficient condition, not a property asserted for arbitrary
equation-(5.87) sequences. No constant root family, cardinality, end form,
forest, global isomorphism or desired label-kernel hypothesis is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (hroot : ∀ (piece : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces piece).1.data.incidence.Line),
  (sequence.pieces piece).1.data.layers.IsRootLine line)

include hroot

/-- Every complete pushout owner has an actual terminal occurrence when
all literal source-piece lines are roots. -/
theorem equation588PushoutLine_exists_terminal_of_allRoot
    (owner : Equation588PushoutLine sequence) :
    ∃ line : (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line,
      equation588PushoutLineMk sequence
        ⟨equation587TerminalPositiveLayer ell, line⟩ = owner := by
  let occurrence :=
    (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
      (equation588LastOccurrenceIndex sequence owner)
  have terminal : occurrence.1.1 = equation587TerminalPositiveLayer ell :=
    equation588LastOccurrence_piece_eq_terminal_of_rootSentinel sequence owner
      (hroot occurrence.1.1 occurrence.1.2)
  rcases occurrence with ⟨⟨piece, line⟩, howner⟩
  change piece = equation587TerminalPositiveLayer ell at terminal
  subst piece
  exact ⟨line, howner⟩

/-- Full inherited-label injectivity follows from actual terminal
occurrences and the terminal piece's literal line-label embedding. -/
theorem equation588PushoutLineLabel_injective_of_allRoot :
    Function.Injective (equation588PushoutLineLabel sequence) := by
  intro first second equal
  obtain ⟨firstLine, firstOwner⟩ :=
    equation588PushoutLine_exists_terminal_of_allRoot sequence hroot first
  obtain ⟨secondLine, secondOwner⟩ :=
    equation588PushoutLine_exists_terminal_of_allRoot sequence hroot second
  have lineLabels :
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels firstLine =
        (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels secondLine := by
    calc
      _ = equation588PushoutLineLabel sequence
          (equation588PushoutLineMk sequence
            ⟨equation587TerminalPositiveLayer ell, firstLine⟩) := rfl
      _ = equation588PushoutLineLabel sequence first := congrArg _ firstOwner
      _ = equation588PushoutLineLabel sequence second := equal
      _ = equation588PushoutLineLabel sequence
          (equation588PushoutLineMk sequence
            ⟨equation587TerminalPositiveLayer ell, secondLine⟩) :=
        congrArg _ secondOwner.symm
      _ = _ := rfl
  have sameLine :=
    (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels.injective lineLabels
  subst secondLine
  exact firstOwner.symm.trans secondOwner

/-- The exact generated-interface label kernel, with no same-label
identification silently added to the quotient. -/
theorem equation588InheritedLabelKernelExact_of_allRoot :
    Equation588InheritedLabelKernelExact sequence :=
  (equation588PushoutLineLabel_injective_iff sequence).mp
    (equation588PushoutLineLabel_injective_of_allRoot sequence hroot)

end

end Boltzmann.HardSphere
