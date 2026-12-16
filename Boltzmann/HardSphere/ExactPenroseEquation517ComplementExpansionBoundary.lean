module

public import Boltzmann.HardSphere.ExactPenroseEquation517PhysicalCarriers

/-!
# Conditional complementary equation-(5.6) expansion for equation (5.17)

The retained-only regular summand in equation (5.17) contains the physical
complementary truncated-flow operator on `[N] \ p(M)`.  This file isolates
the localized equation-(5.6) input needed to recover that operator from the
discarded-complement fiber above one retained molecule.

For a fixed retained molecule, the boundary below contains exactly an
explicit duplicate-free finite enumeration of its discarded complements,
universal summability of the physical complementary flow, one operator for
each discarded complement, and the finite equation-(5.6) operator identity.
Consequently all `tsum` statements over discarded complements are proved
equal, after exact reindexing, to literal finite sums.  In particular,
composition by a fixed left operator uses only finite-sum linear algebra and
no interchange of infinite series.

The final family construction remains conditional.  It requires one such
localized equation-(5.6) boundary for every retained regular molecule and
an exact factorization of each pair summand into a supplied retained Penrose
block followed by its discarded block.  It does not construct those data and
is not the full physical equation (5.17).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## A localized complementary equation-(5.6) boundary -/

/-- Exact finite data identifying the equation-(5.6) expansion over the
discarded-complement fiber above one retained molecule.

The truncation caps are definitionally `parameters.Lambda` and
`parameters.Gamma`; mismatched caps cannot inhabit this structure. -/
structure Definition510Equation517ComplementEquation56Boundary
    {d N : ℕ} (ell : ℕ) {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (time : ℝ≥0)
    (retained : LabeledMolecule) where
  enumeration : Definition55FiniteEnumeration
    (Definition510Equation517DiscardedComplementFiber
      N ell parameters retained)
  complementFlowSummable :
    Definition510Equation517ComplementFlowUniversallySummable
      truncated retained time
  discardedBlock : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained →
    Definition57LinearOperator (Definition51FullConfiguration d N)
  equation56 :
    definition510Equation517ComplementFlowLinearOperator
        truncated retained time complementFlowSummable =
      ∑ slot : Fin enumeration.card,
        discardedBlock (enumeration.equiv slot)

namespace Definition510Equation517ComplementEquation56Boundary

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {parameters : Definition57Parameters}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau parameters.Lambda parameters.Gamma rule}
  {time : ℝ≥0}
  {retained : LabeledMolecule}

/-- Finiteness of the explicit complement enumeration makes every
discarded-block scalar family summable, pointwise in the input density and
output phase point. -/
theorem discardedBlockPointwiseSummable
    (boundary : Definition510Equation517ComplementEquation56Boundary
      ell truncated time retained) :
    Definition57PointwiseSummableLinearOperatorFamily
      boundary.discardedBlock := by
  intro f z
  apply boundary.enumeration.equiv.summable_iff.mp
  exact Summable.of_finite

/-- The pointwise operator `tsum` over all discarded complements is exactly
the physical complementary truncated-flow operator.  The proof first
reindexes to `Fin enumeration.card` and then uses `tsum_fintype`; no Fubini
or infinite-series interchange is involved. -/
theorem discardedBlockOperatorSeries_eq_complementFlow
    (boundary : Definition510Equation517ComplementEquation56Boundary
      ell truncated time retained) :
    definition57LinearOperatorSeries boundary.discardedBlock
        boundary.discardedBlockPointwiseSummable =
      definition510Equation517ComplementFlowLinearOperator
        truncated retained time boundary.complementFlowSummable := by
  apply LinearMap.ext
  intro f
  funext z
  calc
    definition57LinearOperatorSeries boundary.discardedBlock
        boundary.discardedBlockPointwiseSummable f z =
        ∑' discarded, boundary.discardedBlock discarded f z := rfl
    _ = ∑' slot : Fin boundary.enumeration.card,
          boundary.discardedBlock
            (boundary.enumeration.equiv slot) f z :=
      (boundary.enumeration.equiv.tsum_eq
        (fun discarded ↦ boundary.discardedBlock discarded f z)).symm
    _ = ∑ slot : Fin boundary.enumeration.card,
          boundary.discardedBlock
            (boundary.enumeration.equiv slot) f z :=
      tsum_fintype _
    _ = (∑ slot : Fin boundary.enumeration.card,
          boundary.discardedBlock
            (boundary.enumeration.equiv slot)) f z := by
      simp
    _ = definition510Equation517ComplementFlowLinearOperator
        truncated retained time boundary.complementFlowSummable f z := by
      exact congrArg
        (fun operator : Definition57LinearOperator
            (Definition51FullConfiguration d N) ↦ operator f z)
        boundary.equation56.symm

/-- The discarded-block family remains pointwise summable after composition
on the left by any fixed linear operator.  This again follows solely from
the explicit finite enumeration. -/
theorem leftCompDiscardedBlockPointwiseSummable
    (boundary : Definition510Equation517ComplementEquation56Boundary
      ell truncated time retained)
    (left : Definition57LinearOperator
      (Definition51FullConfiguration d N)) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun discarded ↦ left.comp (boundary.discardedBlock discarded)) := by
  intro f z
  apply boundary.enumeration.equiv.summable_iff.mp
  exact Summable.of_finite

/-- A fixed left operator distributes across the discarded-complement
series because that series is reindexed and proved equal to a finite sum.

The proof does not invoke `Summable.tsum_comm`, `Summable.tsum_sigma`, or any
other infinite-sum interchange theorem. -/
theorem leftCompDiscardedBlockOperatorSeries_eq
    (boundary : Definition510Equation517ComplementEquation56Boundary
      ell truncated time retained)
    (left : Definition57LinearOperator
      (Definition51FullConfiguration d N)) :
    definition57LinearOperatorSeries
        (fun discarded ↦ left.comp (boundary.discardedBlock discarded))
        (boundary.leftCompDiscardedBlockPointwiseSummable left) =
      left.comp
        (definition510Equation517ComplementFlowLinearOperator
          truncated retained time boundary.complementFlowSummable) := by
  apply LinearMap.ext
  intro f
  funext z
  calc
    definition57LinearOperatorSeries
        (fun discarded ↦ left.comp (boundary.discardedBlock discarded))
        (boundary.leftCompDiscardedBlockPointwiseSummable left) f z =
        ∑' discarded,
          (left.comp (boundary.discardedBlock discarded)) f z := rfl
    _ = ∑' slot : Fin boundary.enumeration.card,
          (left.comp (boundary.discardedBlock
            (boundary.enumeration.equiv slot))) f z :=
      (boundary.enumeration.equiv.tsum_eq
        (fun discarded ↦
          (left.comp (boundary.discardedBlock discarded)) f z)).symm
    _ = ∑ slot : Fin boundary.enumeration.card,
          (left.comp (boundary.discardedBlock
            (boundary.enumeration.equiv slot))) f z :=
      tsum_fintype _
    _ = (left.comp (∑ slot : Fin boundary.enumeration.card,
          boundary.discardedBlock
            (boundary.enumeration.equiv slot))) f z := by
      simp
    _ = (left.comp
        (definition510Equation517ComplementFlowLinearOperator
          truncated retained time boundary.complementFlowSummable)) f z := by
      rw [← boundary.equation56]

end Definition510Equation517ComplementEquation56Boundary

/-! ## A regular family and the physical retained summand -/

/-- Conditional localized equation-(5.6) data for every retained regular
molecule, together with exact factorization of every regular pair term.

`penroseBlock retained` is the supplied physical retained block denoted
`(S ∘ 1)^{Pen}_M` in equation (5.17).  This structure does not construct that
block.  Its only fields are the per-retained complementary equation-(5.6)
boundary and equality of each pair term with the retained block composed
after the corresponding discarded block. -/
structure Definition510Equation517RegularComplementExpansionBoundary
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (time : ℝ≥0)
    (penroseBlock : Definition510Equation517RegularRetainedIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N))
    (pairOperators : Definition510Equation526RegularPairIndex
      N ell s parameters →
        Definition57LinearOperator (Definition51FullConfiguration d N)) where
  complementEquation56 : ∀ retained :
      Definition510Equation517RegularRetainedIndex N ell s parameters,
    Definition510Equation517ComplementEquation56Boundary
      ell truncated time retained.1
  pairTermFactorization : ∀ retained discarded,
    pairOperators
        ((definition510Equation517RegularPairFiberEquiv
          N ell s parameters).symm ⟨retained, discarded⟩) =
      (penroseBlock retained).comp
        ((complementEquation56 retained).discardedBlock discarded)

namespace Definition510Equation517RegularComplementExpansionBoundary

variable {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {parameters : Definition57Parameters}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau parameters.Lambda parameters.Gamma rule}
  {time : ℝ≥0}
  {penroseBlock : Definition510Equation517RegularRetainedIndex
    N ell s parameters →
      Definition57LinearOperator (Definition51FullConfiguration d N)}
  {pairOperators : Definition510Equation526RegularPairIndex
    N ell s parameters →
      Definition57LinearOperator (Definition51FullConfiguration d N)}

/-- The retained-only regular operator with the exact composition order in
equation (5.17): the complementary flow acts first, followed by the supplied
Penrose block. -/
def physicalRetainedOperator
    (boundary : Definition510Equation517RegularComplementExpansionBoundary
      truncated time penroseBlock pairOperators)
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  (penroseBlock retained).comp
    (definition510Equation517ComplementFlowLinearOperator
      truncated retained.1 time
        (boundary.complementEquation56 retained).complementFlowSummable)

/-- The exact regular pair factorization, exposed using the complement
operator family already used by the retained-fiber collapse interface. -/
theorem complementOperators_eq_penrose_comp_discardedBlock
    (boundary : Definition510Equation517RegularComplementExpansionBoundary
      truncated time penroseBlock pairOperators)
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters)
    (discarded : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained.1) :
    definition510Equation517RegularComplementOperators
        pairOperators retained discarded =
      (penroseBlock retained).comp
        ((boundary.complementEquation56 retained).discardedBlock
          discarded) :=
  boundary.pairTermFactorization retained discarded

/-- The per-retained localized equation-(5.6) data and pair factorization
construct exactly the regular fiber-collapse boundary used by the retained
series API.

This theorem is conditional: it does not build any complement enumeration,
equation-(5.6) identity, Penrose block, or pair factorization. -/
theorem toRegularFiberCollapseBoundary
    (boundary : Definition510Equation517RegularComplementExpansionBoundary
      truncated time penroseBlock pairOperators) :
    Definition510Equation517RegularFiberCollapseBoundary
      pairOperators boundary.physicalRetainedOperator where
  complementaryTsum_eq retained f z := by
    calc
      (∑' discarded,
          definition510Equation517RegularComplementOperators
            pairOperators retained discarded f z) =
          ∑' discarded,
            ((penroseBlock retained).comp
              ((boundary.complementEquation56 retained).discardedBlock
                discarded)) f z := by
        apply tsum_congr
        intro discarded
        exact congrArg
          (fun operator : Definition57LinearOperator
              (Definition51FullConfiguration d N) ↦ operator f z)
          (boundary.complementOperators_eq_penrose_comp_discardedBlock
            retained discarded)
      _ = boundary.physicalRetainedOperator retained f z := by
        exact congrArg
          (fun operator : Definition57LinearOperator
              (Definition51FullConfiguration d N) ↦ operator f z)
          ((boundary.complementEquation56 retained
            ).leftCompDiscardedBlockOperatorSeries_eq
              (penroseBlock retained))

end Definition510Equation517RegularComplementExpansionBoundary

end

end Boltzmann.HardSphere
