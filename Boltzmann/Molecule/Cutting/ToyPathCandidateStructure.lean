module

public import Boltzmann.Molecule.Cutting.ToyPathLabelKernel
public import Boltzmann.HardSphere.Equation588CandidateInitialLinkData

/-!
# Original structural counts of the native path candidate

The equation-(5.88) candidate retains each tagged source atom and port.
Its edge slots are original surviving edges, actual compression bonds, or
empty ends. Consequently full C-source pieces give a full C-candidate.
The original first-piece link equivalence and the actual terminal-line
equivalence give their respective counts. No equivalence is manufactured
from those numerical consequences.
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

/-- Every candidate atom has the kind of its actual tagged source atom. -/
theorem toy_equation588Candidate_isCMolecule
    (hC : ∀ piece, (sequence.pieces piece).1.data.incidence.IsCMolecule) :
    (equation588CandidateRawIncidence sequence).IsCMolecule := by
  intro atom
  obtain ⟨⟨piece, sourceAtom⟩, rfl⟩ :=
    (equation588TaggedAtomEquivIdentity sequence).surjective atom
  exact (equation588CandidateRawIncidence_atomKind_naming sequence
    ⟨piece, sourceAtom⟩).trans (hC piece sourceAtom)

/-- Surviving original full edges and newly inserted bonds or empty ends
cannot produce a fixed end in the native candidate. -/
theorem toy_equation588Candidate_isFull
    (hfull : ∀ piece, (sequence.pieces piece).1.data.incidence.IsFull) :
    (equation588CandidateRawIncidence sequence).IsFull := by
  apply (equation588CandidateRawIncidence sequence).isFull_iff_no_fixedEnd.mpr
  intro edge
  obtain ⟨slot, rfl⟩ := (equation588GlobalEdgeSlotEquivIdentity sequence).surjective edge
  rw [equation588CandidateRawIncidence_edgeForm_naming]
  rcases slot with source | bond | empty
  · exact ((sequence.pieces source.1.1).1.data.incidence.isFull_iff_no_fixedEnd.mp
      (hfull source.1.1)) source.1.2
  · simp only [equation588GlobalEdgeSlotForm_bond, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [equation588GlobalEdgeSlotForm_allEmpty, ne_eq, reduceCtorEq, not_false_eq_true]

/-- The atom count is the sum of the actual source atom carriers. -/
theorem toy_equation588Candidate_atomCount :
    (equation588CandidateRawIncidence sequence).atomCount =
      ∑ piece, (sequence.pieces piece).1.data.incidence.atomCount := by
  change Fintype.card (Equation588TaggedAtom sequence) = _
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Σ piece, (sequence.pieces piece).1.data.incidence.Atom) = _
  rw [Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, RawIncidence.Atom, Identity.card]

/-- The port count is the sum of the actual source port carriers. -/
theorem toy_equation588Candidate_portCount :
    (equation588CandidateRawIncidence sequence).portCount =
      ∑ piece, (sequence.pieces piece).1.data.incidence.portCount := by
  change Fintype.card (Equation588TaggedPort sequence) = _
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Σ piece, (sequence.pieces piece).1.data.incidence.Port) = _
  rw [Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, RawIncidence.Port, Identity.card]

/-- The existing original-link equivalence keeps exactly the first piece's
links. The statement also applies when that actual carrier is empty. -/
theorem toy_equation588Candidate_linkCount :
    (equation588CandidateRawIncidence sequence).linkCount =
      (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.linkCount := by
  simpa only [RawIncidence.Link, Identity.card] using
    Fintype.card_congr (equation588CandidateRawLinkEquivFirstPieceLink sequence)

/-- Actual terminal occurrences exhaust the candidate lines when every
nonterminal line is a root. Terminal nonroot lines remain permitted. -/
theorem toy_equation588Candidate_lineCount_of_nonterminal_roots
    (hroot : ∀ piece : PositiveCumulantLayerIndex ell.1,
      piece ≠ equation587TerminalPositiveLayer ell →
        ∀ line : (sequence.pieces piece).1.data.incidence.Line,
          (sequence.pieces piece).1.data.layers.IsRootLine line) :
    (equation588CandidateRawIncidence sequence).lineCount =
      (sequence.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.lineCount := by
  change Fintype.card (Equation588PushoutLine sequence) = _
  simpa only [RawIncidence.Line, Identity.card] using
    (Fintype.card_congr
      (toy_equation588TerminalLineEquiv_of_nonterminal_roots sequence hroot)).symm

end

end Boltzmann.HardSphere
