module

public import Boltzmann.HardSphere.ExactPenroseEquation529FullBoundedExtension
public import Boltzmann.HardSphere.Definition514MarkedNormalizedOrbitAverage
public import Boltzmann.HardSphere.Equation588FullPiecesLayerCutRecovery

/-!
# Support of the existing full-bounded marked Penrose weights

The existing zero extension is defined on every original one-layer molecule.
Its actual non-root integral and finite Remark-5.13 orbit average vanish on
non-full molecules. Nonzero weights therefore imply fullness; no fullness
assumption is added to the original source or target carrier.

For a selected piece of a genuine (5.87) representative sequence, this proves
that every consumed endpoint is free whenever its marked orbit weight is
nonzero. The marking is exactly the preceding literal root set. In particular,
the fixed consumed endpoints responsible for the structural non-injectivity
cannot support these weights.

This is a support theorem for the already defined full-bounded extension.
Identifying that family with the physical recurrence, assembling its iterated
weights, and descending the resulting sum to the original exact-F root fiber
are separate obligations. No such identification is assumed or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators

noncomputable section

variable {d N layer : ℕ} {caps : Definition57Parameters} {Q : Finset ℕ}

/-- The actual marked non-root integral vanishes outside the existing
full-bounded domain, for every input and every literal root configuration. -/
theorem definition514_fullBounded_weight_zero_of_outside
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N layer))
    (marked : Definition514MarkedExactFAtRoot caps layer Q)
    (outside : ¬ Definition57IsFullBounded N (definition514MarkedOneLayerMolecule marked))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542UncheckedPenroseWeight
      (definition57FullBoundedPenroseExtend penrose) marked epsilon fA EH z = 0 := by
  simp [definition514MarkedEquation542UncheckedPenroseWeight,
    definition57FullBoundedPenroseExtend, outside]

/-- Every term in the genuine root-fixing orbit has the same underlying
incidence data. Thus the entire factorial-normalized average vanishes on a
non-full source, without an integrability or orbit-constancy premise. -/
theorem definition514_fullBounded_orbitAverage_zero_of_not_full
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N layer))
    (marked : Definition514MarkedExactFAtRoot caps layer Q)
    (notFull : ¬ marked.molecule.1.data.IsFull)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitAverage
      (definition57FullBoundedPenroseExtend penrose) marked epsilon fA cumulant z = 0 := by
  unfold definition514MarkedEquation542OrbitAverage definition514MarkedEquation542OrbitSum
  have zero : ∀ permutation : NonrootLinePermutation marked.molecule.1,
      definition514MarkedEquation542UncheckedPenroseWeight
        (definition57FullBoundedPenroseExtend penrose)
        (definition514MarkedRelabelByNonrootPermutation marked permutation) epsilon fA
        (cumulant.value
          (definition514MarkedRelabelByNonrootPermutation marked permutation).previousLabels) z = 0 := by
    intro permutation
    apply definition514_fullBounded_weight_zero_of_outside
    intro inside
    exact notFull inside.2
  simp only [zero, Finset.sum_const_zero, zero_div]

/-- Fullness is a consequence of a nonzero actual orbit average, not an
additional restriction on the original marked carrier. -/
theorem definition514_fullBounded_full_of_orbitAverage_ne_zero
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N layer))
    (marked : Definition514MarkedExactFAtRoot caps layer Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (nonzero : definition514MarkedEquation542OrbitAverage
      (definition57FullBoundedPenroseExtend penrose) marked epsilon fA cumulant z ≠ 0) :
    marked.molecule.1.data.IsFull := by
  by_contra notFull
  exact nonzero (definition514_fullBounded_orbitAverage_zero_of_not_full
    penrose marked notFull epsilon fA cumulant z)

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Mark an actual selected piece by its literal preceding root set. The
subset certificate is derived from the sequence's root-descent condition. -/
def equation587PieceMarked
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1) :
    Definition514MarkedExactFAtRoot
      (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
      piece.1 (sequence.roots (equation587CurrentRootIndex piece)) where
  molecule := sequence.pieces piece
  previousLabels := sequence.roots (equation587PreviousRootIndex piece)
  previousLabels_subset := sequence.previousRoot_subset_labelSet piece

/-- A nonzero existing marked weight at the actual preceding-root marking
discharges the consumed-end condition needed by the structural inverse.
No initial-link kernel or candidate-isomorphism premise is required. -/
theorem equation587_consumedEndsFree_of_fullBounded_orbitAverage_ne_zero
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N piece.1))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d
      (sequence.roots (equation587CurrentRootIndex piece)))
    (nonzero : definition514MarkedEquation542OrbitAverage
      (definition57FullBoundedPenroseExtend penrose) (equation587PieceMarked sequence piece)
      epsilon fA cumulant z ≠ 0) :
    ∀ edge : (sequence.pieces piece).1.data.incidence.Edge,
      Equation588TaggedEdgeConsumed (sequence := sequence) ⟨piece, edge⟩ →
      (sequence.pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free := by
  exact equation588TaggedEdgeConsumed_free_of_isFull sequence piece
    (definition514_fullBounded_full_of_orbitAverage_ne_zero penrose
      (equation587PieceMarked sequence piece) epsilon fA cumulant z nonzero)

end
end Boltzmann.HardSphere
