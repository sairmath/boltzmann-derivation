module

public import Boltzmann.HardSphere.Equation588InitialForestSummandBridge
public import Boltzmann.HardSphere.Equation588CoherentLabelFreshening

/-!
# Freshening preserves the complete literal initial forest

Source: initial links in Definition 3.1(3), printed page 26; the literal
forest L after (5.71), printed page 54; and (5.87)--(5.88), printed
pages 57--58, of the locked arXiv:2408.07818v3 paper.

Each actual endpoint label of a first-piece initial link belongs to the
prescribed H0. Existing previous-interface preservation therefore fixes
every entire unordered pair, not just its support. Raw link identities
remain unchanged, so the full pair finset and the same forest realization
are preserved.

The full corrected representative and exact H root-fiber constructors use
the original coherent source sequence, its required-label kernel, terminal
root cap, and original literal forest realization. The stronger inherited-
label kernel of the fresh sequence is derived by the existing coherent
freshening theorem. The inserted class is literally the fresh candidate's
class, not an asserted equality to an unfreshened candidate. No arbitrary-
sequence kernel, full source-class independence, reverse coverage, finite
root-fiber enumeration, or complete (5.71)/(5.88) identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Freshening fixes both actual endpoints of every first-piece initial
link, because the complete incident-label support is the prescribed H0. -/
theorem equation588FreshFirstPiece_initialLinkLabelPair_eq_old
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence)
    (link : data.firstPiece.data.incidence.Link) :
    equation571InitialLinkLabelPair
        (equation588FreshPiece
          data.toEquation587ExactRegularRepresentativeSequence hkernel
          (equation588FirstPositiveLayer ell)) link =
      equation571InitialLinkLabelPair data.firstPiece link := by
  apply Sym2.map_congr
  intro line incident
  apply equation588FreshPieceLabeling_apply_previous
  rw [equation588PreviousRootIndex_first_eq_zeroRootIndex]
  rw [← data.firstInitialLinkLabelSet_eq]
  exact (mem_initialLinkLabelSet data.firstPiece _).mpr
    ⟨line, ⟨link, incident⟩, rfl⟩

/-- Equality of the complete unordered endpoint-pair finsets, not only
equality of their vertex support. Raw initial-link identities are unchanged. -/
theorem equation588FreshFirstPiece_initialLinkLabelPairs_eq_old
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence) :
    equation571InitialLinkLabelPairs
        (equation588FreshPiece
          data.toEquation587ExactRegularRepresentativeSequence hkernel
          (equation588FirstPositiveLayer ell)) =
      equation571InitialLinkLabelPairs data.firstPiece := by
  unfold equation571InitialLinkLabelPairs
  apply Finset.image_congr
  intro link _belongs
  exact equation588FreshFirstPiece_initialLinkLabelPair_eq_old
    data hkernel link

/-- The same literal source forest realizes the fresh first piece exactly
when it realizes the original one. No new forest is selected. -/
theorem equation588FreshFirstPiece_realizes_iff_old
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence)
    (forest : Equation571InitialForestSummand
      (data.roots (equation588ZeroRootIndex ell))) :
    forest.Realizes
        (equation588FreshPiece
          data.toEquation587ExactRegularRepresentativeSequence hkernel
          (equation588FirstPositiveLayer ell)) ↔
      forest.Realizes data.firstPiece := by
  unfold Equation571InitialForestSummand.Realizes
  rw [equation588FreshFirstPiece_initialLinkLabelPairs_eq_old]

/-- Full corrected representative membership after coherent freshening,
using only the required-label kernel and the original literal forest witness.
This does not identify the fresh candidate with any original candidate. -/
theorem equation588FreshCandidate_exactIsFRepresentative_of_literalInitialForest
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (hterminal : H.card ≤ parameters.A ell.1)
    (forest : Equation571InitialForestSummand
      (sequence.roots (equation588ZeroRootIndex ell)))
    (identification : forest.Realizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1) :
    MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)
      (equation588CandidateLabeledMolecule
        (equation588FreshSequence sequence hkernel)
        (equation588FreshSequence_inheritedLabelKernelExact sequence hkernel)) := by
  let data := equation588PregluingDataOfLiteralInitialForest
    sequence forest identification
  apply equation588Candidate_exactIsFRepresentative_of_literalInitialForest
    (equation588FreshSequence sequence hkernel)
    (equation588FreshSequence_inheritedLabelKernelExact sequence hkernel)
    hterminal forest
  exact (equation588FreshFirstPiece_realizes_iff_old
    data hkernel forest).mpr identification

/-- Exact forward root-fiber construction after freshening. The original
source forest and its full realization are retained, and only the required
label kernel is supplied. No source-quotient coherence is asserted. -/
def equation588FreshCandidateSourceExactFRootFiberOfLiteralInitialForest
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (hterminal : H.card ≤ parameters.A ell.1)
    (forest : Equation571InitialForestSummand
      (sequence.roots (equation588ZeroRootIndex ell)))
    (identification : forest.Realizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1) :
    Proposition325SourceExactFRootFiber parameters ell H :=
  ⟨Quotient.mk _
    ⟨equation588CandidateLabeledMolecule
        (equation588FreshSequence sequence hkernel)
        (equation588FreshSequence_inheritedLabelKernelExact sequence hkernel),
      equation588FreshCandidate_exactIsFRepresentative_of_literalInitialForest
        sequence hkernel hterminal forest identification⟩,
    equation588CandidateLabeledMolecule_rootLabelSet_eq
      (equation588FreshSequence sequence hkernel)
      (equation588FreshSequence_inheritedLabelKernelExact sequence hkernel)⟩

/-- The inserted root-fiber value is literally the class of the fresh
candidate, with no claimed equality to an unfreshened candidate class. -/
@[simp] theorem equation588FreshCandidateSourceExactFRootFiberOfLiteralInitialForest_class
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (hterminal : H.card ≤ parameters.A ell.1)
    (forest : Equation571InitialForestSummand
      (sequence.roots (equation588ZeroRootIndex ell)))
    (identification : forest.Realizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1) :
    (equation588FreshCandidateSourceExactFRootFiberOfLiteralInitialForest
        sequence hkernel hterminal forest identification).1 =
      (Quotient.mk _
        ⟨equation588CandidateLabeledMolecule
            (equation588FreshSequence sequence hkernel)
            (equation588FreshSequence_inheritedLabelKernelExact sequence hkernel),
          equation588FreshCandidate_exactIsFRepresentative_of_literalInitialForest
            sequence hkernel hterminal forest identification⟩ :
        ExactDefinition320F (parameters.fParameters ell)) := rfl

end

end Boltzmann.HardSphere
