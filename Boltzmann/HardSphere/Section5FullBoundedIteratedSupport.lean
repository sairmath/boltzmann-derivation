module

public import Boltzmann.HardSphere.Section5FullBoundedMarkedSupport
public import Boltzmann.HardSphere.Section5Equation588ConsumedFreeIndex

/-!
# Support through the ordered marked non-root integrals

The selected representative sequence carries literal root sets at every
layer. Iterate the existing full-bounded marked integral, feeding the entire
preceding output into the next marked input. This is an ordered nested
integral, not a product of scalar values at chosen configurations.

If any selected piece is non-full, its operator is zero. Linearity of every
later Penrose operator then propagates that zero to the terminal output.
Consequently a nonzero iterated value constructs the consumed-end condition
of the existing reversible source domain. No condition on the intermediate
values, integrability, or coarse-class injectivity is assumed.

This does not identify the full-bounded family with the physical recurrence,
replace the unsigned operator in (5.86), or establish class multiplicities
in (5.87). Those identifications remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
noncomputable section

/-- The actual marked integral sends a zero preceding input to zero.
Only the existing Penrose operator's linearity is used. -/
theorem definition514MarkedEquation542UncheckedPenroseWeight_zero_input
    {d layer : ℕ} {caps : Definition57Parameters} {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d layer)
    (marked : Definition514MarkedExactFAtRoot caps layer Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ) :
    definition514MarkedEquation542UncheckedPenroseWeight penrose marked epsilon fA 0 = 0 := by
  have input : definition514MarkedEquation542Input d marked fA 0 = 0 := by
    funext z
    simp [definition514MarkedEquation542Input]
  have operatorZero := (penrose (definition514MarkedOneLayerMolecule marked)).map_zero
  funext z
  unfold definition514MarkedEquation542UncheckedPenroseWeight
  rw [input]
  erw [operatorZero]
  simp

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ} {d N : ℕ}

private def rootIndex (n : ℕ) (bounded : n ≤ ell.1) : CumulantLayerIndex ell.1 :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩

private def nextPiece (n : ℕ) (bounded : n + 1 ≤ ell.1) : PositiveCumulantLayerIndex ell.1 :=
  ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩

/-- The actual ordered nested marked integrals through layer `n`, keeping
each preceding literal root carrier, density, epsilon factor and non-root
integral. No orbit or quotient normalization is inserted into this
representative-level term. -/
def equation587FullBoundedIteratedWeight
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (penrose : ∀ piece : PositiveCumulantLayerIndex ell.1,
      Definition57SubdomainCarrierExactPenroseFamily d (definition57FullBoundedEmbedding N piece.1))
    (epsilon : ℝ) (fA : PositiveCumulantLayerIndex ell.1 → Boltzmann.PhasePoint d → ℝ)
    (initial : Definition514RootLabelConfiguration d (sequence.roots (equation588ZeroRootIndex ell)) → ℝ) :
    (n : ℕ) → (bounded : n ≤ ell.1) →
      Definition514RootLabelConfiguration d (sequence.roots (rootIndex n bounded)) → ℝ
  | 0, _ => initial
  | n + 1, bounded =>
      definition514MarkedEquation542UncheckedPenroseWeight
        (definition57FullBoundedPenroseExtend (penrose (nextPiece n bounded)))
        (equation587PieceMarked sequence (nextPiece n bounded)) epsilon (fA (nextPiece n bounded))
        (equation587FullBoundedIteratedWeight sequence penrose epsilon fA initial n (by omega))

/-- A non-full selected piece makes every later nested output identically
zero. In particular no nonzero-intermediate-weight premise is needed. -/
theorem equation587FullBoundedIteratedWeight_zero_of_nonfull_piece
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (penrose : ∀ piece : PositiveCumulantLayerIndex ell.1,
      Definition57SubdomainCarrierExactPenroseFamily d (definition57FullBoundedEmbedding N piece.1))
    (epsilon : ℝ) (fA : PositiveCumulantLayerIndex ell.1 → Boltzmann.PhasePoint d → ℝ)
    (initial : Definition514RootLabelConfiguration d (sequence.roots (equation588ZeroRootIndex ell)) → ℝ)
    (n : ℕ) (bounded : n ≤ ell.1)
    (piece : PositiveCumulantLayerIndex ell.1) (included : piece.1 ≤ n)
    (notFull : ¬ (sequence.pieces piece).1.data.IsFull) :
    equation587FullBoundedIteratedWeight sequence penrose epsilon fA initial n bounded = 0 := by
  induction n with
  | zero =>
      have positive := (Finset.mem_Icc.mp piece.2).1
      omega
  | succ n ih =>
      by_cases last : piece.1 = n + 1
      · have same : nextPiece n bounded = piece := Subtype.ext last.symm
        funext z
        unfold equation587FullBoundedIteratedWeight
        apply definition514_fullBounded_weight_zero_of_outside
        intro inside
        apply notFull
        have full : (sequence.pieces (nextPiece n bounded)).1.data.IsFull := inside.2
        exact (congrArg (fun p : PositiveCumulantLayerIndex ell.1 =>
          (sequence.pieces p).1.data.IsFull) same).mp full
      · have previous := ih (by omega) (by omega)
        unfold equation587FullBoundedIteratedWeight
        rw [previous]
        exact definition514MarkedEquation542UncheckedPenroseWeight_zero_input _ _ _ _

/-- A single nonzero terminal value forces every original selected piece
to be full, without assuming nonzero intermediate values. -/
theorem equation587FullBoundedIteratedWeight_full_of_ne_zero
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (penrose : ∀ piece : PositiveCumulantLayerIndex ell.1,
      Definition57SubdomainCarrierExactPenroseFamily d (definition57FullBoundedEmbedding N piece.1))
    (epsilon : ℝ) (fA : PositiveCumulantLayerIndex ell.1 → Boltzmann.PhasePoint d → ℝ)
    (initial : Definition514RootLabelConfiguration d (sequence.roots (equation588ZeroRootIndex ell)) → ℝ)
    (z : Definition514RootLabelConfiguration d (sequence.roots (equation587TerminalRootIndex ell)))
    (nonzero : equation587FullBoundedIteratedWeight sequence penrose epsilon fA initial ell.1 le_rfl z ≠ 0) :
    ∀ piece : PositiveCumulantLayerIndex ell.1, (sequence.pieces piece).1.data.IsFull := by
  intro piece
  by_contra notFull
  have zero := equation587FullBoundedIteratedWeight_zero_of_nonfull_piece sequence penrose epsilon fA
    initial ell.1 le_rfl piece (Finset.mem_Icc.mp piece.2).2 notFull
  exact nonzero (congrFun zero z)

/-- All consumed ends of a sequence with nonzero terminal nested weight are
free, on the original representative carrier. -/
theorem equation587FullBoundedIteratedWeight_consumedEndsFree_of_ne_zero
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (penrose : ∀ piece : PositiveCumulantLayerIndex ell.1,
      Definition57SubdomainCarrierExactPenroseFamily d (definition57FullBoundedEmbedding N piece.1))
    (epsilon : ℝ) (fA : PositiveCumulantLayerIndex ell.1 → Boltzmann.PhasePoint d → ℝ)
    (initial : Definition514RootLabelConfiguration d (sequence.roots (equation588ZeroRootIndex ell)) → ℝ)
    (z : Definition514RootLabelConfiguration d (sequence.roots (equation587TerminalRootIndex ell)))
    (nonzero : equation587FullBoundedIteratedWeight sequence penrose epsilon fA initial ell.1 le_rfl z ≠ 0) :
    ∀ piece : PositiveCumulantLayerIndex ell.1,
      ∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
        Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
        (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free := by
  intro piece
  exact equation588TaggedEdgeConsumed_free_of_isFull sequence piece
    (equation587FullBoundedIteratedWeight_full_of_ne_zero sequence penrose epsilon fA initial z nonzero piece)

/-- Nonzero actual nested weight supplies the reversible-end field of the
existing source domain. The exact numerical caps and initial forest are
retained explicitly; the underlying selected sequence is unchanged. -/
def equation587FullBoundedIteratedWeight_consumedFreeIndex
    (input : Equation588ExactRegularPregluingData parameters ell H)
    (rootCaps : ∀ piece : PositiveCumulantLayerIndex ell.1,
      (input.roots (equation587CurrentRootIndex piece)).card ≤ parameters.A piece.1)
    (initialForest : (input.pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
      (input.pieces (equation588FirstPositiveLayer ell)).1.wellFormed)
    (penrose : ∀ piece : PositiveCumulantLayerIndex ell.1,
      Definition57SubdomainCarrierExactPenroseFamily d (definition57FullBoundedEmbedding N piece.1))
    (epsilon : ℝ) (fA : PositiveCumulantLayerIndex ell.1 → Boltzmann.PhasePoint d → ℝ)
    (initial : Definition514RootLabelConfiguration d (input.roots (equation588ZeroRootIndex ell)) → ℝ)
    (z : Definition514RootLabelConfiguration d (input.roots (equation587TerminalRootIndex ell)))
    (nonzero : equation587FullBoundedIteratedWeight input.toEquation587ExactRegularRepresentativeSequence
      penrose epsilon fA initial ell.1 le_rfl z ≠ 0) :
    Section5Equation588.ConsumedFreeIndex parameters ell H where
  toEquation588ExactRegularPregluingData := input
  consumedFree := equation587FullBoundedIteratedWeight_consumedEndsFree_of_ne_zero
    input.toEquation587ExactRegularRepresentativeSequence penrose epsilon fA initial z nonzero
  rootCaps := rootCaps
  initialForest := initialForest

end
end Boltzmann.HardSphere
