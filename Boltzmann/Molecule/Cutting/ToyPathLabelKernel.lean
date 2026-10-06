module

public import Boltzmann.HardSphere.Equation588CandidateOccurringLineEquiv

/-!
# Literal line labels for a path sequence with nonterminal roots

The two-layer path construction needs every lower line to continue through
the adjacent interface, while most terminal lines may end physically.
Only the nonterminal source lines therefore carry a root-sentinel premise.
The greatest actual occurrence of each pushout line must be terminal:
otherwise the existing adjacent-interface theorem supplies a later one.

The original terminal projection is then an actual equivalence. Its
surjectivity comes from these occurrences and its injectivity from the
existing fixed-piece theorem, never from an equality of finite counts.
Literal label injectivity in that same terminal piece discharges the full
inherited-label kernel of the existing equation-(5.88) construction.
No raw incidence, quotient relation, or label convention is redefined.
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
variable (hroot : ∀ piece : PositiveCumulantLayerIndex ell.1,
  piece ≠ equation587TerminalPositiveLayer ell →
    ∀ line : (sequence.pieces piece).1.data.incidence.Line,
      (sequence.pieces piece).1.data.layers.IsRootLine line)

include hroot

/-- Nonterminal roots force every actual pushout owner to occur in the
terminal source piece, without restricting that piece's finish layers. -/
theorem toy_equation588PushoutLine_exists_terminal_of_nonterminal_roots
    (owner : Equation588PushoutLine sequence) :
    ∃ line : (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line,
      equation588PushoutLineMk sequence
        ⟨equation587TerminalPositiveLayer ell, line⟩ = owner := by
  let occurrence :=
    (equation588PushoutLineOccurrenceEquivIndex sequence owner).symm
      (equation588LastOccurrenceIndex sequence owner)
  have terminal : occurrence.1.1 = equation587TerminalPositiveLayer ell := by
    by_contra hne
    exact hne (equation588LastOccurrence_piece_eq_terminal_of_rootSentinel
      sequence owner (hroot occurrence.1.1 hne occurrence.1.2))
  rcases occurrence with ⟨⟨piece, line⟩, howner⟩
  change piece = equation587TerminalPositiveLayer ell at terminal
  subst piece
  exact ⟨line, howner⟩

/-- The literal terminal projection is bijective on the existing pushout.
The map retains the actual terminal line and its tagged occurrence. -/
def toy_equation588TerminalLineEquiv_of_nonterminal_roots :
    (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line ≃
      Equation588PushoutLine sequence :=
  Equiv.ofBijective
    (fun line => equation588PushoutLineMk sequence
      ⟨equation587TerminalPositiveLayer ell, line⟩)
    ⟨equation588PushoutLineMk_injective_at_piece
        (sequence := sequence) (equation587TerminalPositiveLayer ell),
      toy_equation588PushoutLine_exists_terminal_of_nonterminal_roots sequence hroot⟩

/-- Equal inherited labels already merge through the actual interfaces if
all nonterminal lines are roots. Terminal nonroot lines remain allowed. -/
theorem toy_equation588InheritedLabelKernelExact_of_nonterminal_roots :
    Equation588InheritedLabelKernelExact sequence := by
  apply (equation588PushoutLineLabel_injective_iff sequence).mp
  let terminalEquiv :=
    toy_equation588TerminalLineEquiv_of_nonterminal_roots sequence hroot
  intro first second hlabel
  obtain ⟨firstLine, rfl⟩ := terminalEquiv.surjective first
  obtain ⟨secondLine, rfl⟩ := terminalEquiv.surjective second
  have lineLabels :
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels firstLine =
        (sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels secondLine :=
    hlabel
  exact congrArg terminalEquiv
    ((sequence.pieces (equation587TerminalPositiveLayer ell)).1.labels.injective lineLabels)

end

end Boltzmann.HardSphere
