module

public import Boltzmann.HardSphere.ExactPenroseEquation517Series

/-!
# Retained-only fibers toward equation (5.17)

The regular and error series obtained after equation (5.26) are indexed by
pairs `(M, M')`.  The two sums displayed in equation (5.17), however, are
indexed only by the retained molecule `M`.  This file isolates that last
carrier and analytic step without suppressing the complementary molecule.

For each branch, the literal equation-(5.26) pair carrier is proved
equivalent to a sigma type consisting of an exact retained representative
whose labels lie in `[1,N]` and the exact fiber of admissible discarded
complements above it.  Pair-family pointwise summability transports across
these equivalences.  Its sigma-factor and sigma consequences give the inner
and retained-family summability needed for Fubini, so the only additional
collapse boundary is the pointwise complementary-series identity for each
retained molecule.

The resulting statements are conditional retained-only operator-series
identities toward equation (5.17).  They do not construct the physical
complementary equation-(5.6) identity, the equation-(5.25)/(5.26) bijection
boundaries, or the physical operator summands.  The error branch remains the
literal `F_Lambda^err` branch.  The `O_1` statements below are the pointwise
operator lifting of the scalar inequality in Definition 1.6(7), and no such
domination is inferred without its displayed termwise premise.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Exact retained-only carriers and complementary fibers -/

/-- The retained-only regular index printed in the first sum of (5.17): an
exact `F_Lambda` representative using only labels from `[1,N]`. -/
abbrev Definition510Equation517RegularRetainedIndex
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {M : LabeledMolecule //
    Definition57ExactIsFRepresentative parameters ell s M ∧
      M.labels.labelSet ⊆ Finset.Icc 1 N}

/-- The retained-only error index printed in the second sum of (5.17): an
exact `F_Lambda^err` representative using only labels from `[1,N]`.  The
saturated-component clause of the error predicate is preserved literally. -/
abbrev Definition510Equation517ErrorRetainedIndex
    (N ell s : ℕ) (parameters : Definition57Parameters) :=
  {M : LabeledMolecule //
    Definition57ExactIsFErrorRepresentative parameters ell s M ∧
      M.labels.labelSet ⊆ Finset.Icc 1 N}

/-- The exact discarded-complement fiber above one retained molecule.

This is precisely the `M'` part of the equation-(5.26) pair carrier: a
one-layer bounded C-molecule whose physical labels are the complement of the
retained labels in `[1,N]`. -/
structure Definition510Equation517DiscardedComplementFiber
    (N ell : ℕ) (parameters : Definition57Parameters)
    (retained : LabeledMolecule) where
  discarded : LabeledMolecule
  discarded_singleLayer :
    Definition57IsSingleLayerAt ell discarded
  discarded_isCMolecule : discarded.data.IsCMolecule
  discarded_bounded :
    Definition57ExactEveryClusterWithinBounds parameters discarded
  discardedLabels_eq :
    discarded.labels.labelSet =
      Finset.Icc 1 N \ retained.labels.labelSet

/-! ## Exact pair-to-fiber equivalences -/

/-- The regular equation-(5.26) pair carrier is exactly the sigma type of a
retained-only regular representative and one admissible discarded complement
above it. -/
def definition510Equation517RegularPairFiberEquiv
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation526RegularPairIndex N ell s parameters ≃
      Σ retained : Definition510Equation517RegularRetainedIndex
          N ell s parameters,
        Definition510Equation517DiscardedComplementFiber
          N ell parameters retained.1 where
  toFun pair :=
    ⟨⟨pair.1.retained.1, pair.2, pair.1.retainedLabels_subset⟩,
      ⟨pair.1.discarded, pair.1.discarded_singleLayer,
        pair.1.discarded_isCMolecule, pair.1.discarded_bounded,
        pair.1.discardedLabels_eq⟩⟩
  invFun fiber :=
    ⟨⟨⟨fiber.1.1, Or.inl fiber.1.2.1⟩, fiber.1.2.2,
        fiber.2.discarded, fiber.2.discarded_singleLayer,
        fiber.2.discarded_isCMolecule, fiber.2.discarded_bounded,
        fiber.2.discardedLabels_eq⟩,
      fiber.1.2.1⟩
  left_inv pair := by
    apply Subtype.ext
    rfl
  right_inv fiber := by
    rcases fiber with ⟨retained, discarded⟩
    rcases retained with ⟨retained, regular, labels⟩
    rcases discarded with
      ⟨discarded, singleLayer, isCMolecule, bounded, labelsEq⟩
    rfl

/-- The error equation-(5.26) pair carrier is exactly the sigma type of a
retained-only error representative and one admissible discarded complement
above it. -/
def definition510Equation517ErrorPairFiberEquiv
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation526ErrorPairIndex N ell s parameters ≃
      Σ retained : Definition510Equation517ErrorRetainedIndex
          N ell s parameters,
        Definition510Equation517DiscardedComplementFiber
          N ell parameters retained.1 where
  toFun pair :=
    ⟨⟨pair.1.retained.1, pair.2, pair.1.retainedLabels_subset⟩,
      ⟨pair.1.discarded, pair.1.discarded_singleLayer,
        pair.1.discarded_isCMolecule, pair.1.discarded_bounded,
        pair.1.discardedLabels_eq⟩⟩
  invFun fiber :=
    ⟨⟨⟨fiber.1.1, Or.inr fiber.1.2.1⟩, fiber.1.2.2,
        fiber.2.discarded, fiber.2.discarded_singleLayer,
        fiber.2.discarded_isCMolecule, fiber.2.discarded_bounded,
        fiber.2.discardedLabels_eq⟩,
      fiber.1.2.1⟩
  left_inv pair := by
    apply Subtype.ext
    rfl
  right_inv fiber := by
    rcases fiber with ⟨retained, discarded⟩
    rcases retained with ⟨retained, error, labels⟩
    rcases discarded with
      ⟨discarded, singleLayer, isCMolecule, bounded, labelsEq⟩
    rfl

/-! ## Complementary operator families and explicit Fubini boundaries -/

/-- The regular operator family restricted to the discarded-complement
fiber above a fixed retained molecule. -/
def definition510Equation517RegularComplementOperators
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526RegularPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters) :
    Definition510Equation517DiscardedComplementFiber
        N ell parameters retained.1 → Definition57LinearOperator X :=
  fun discarded ↦ pairOperators
    ((definition510Equation517RegularPairFiberEquiv
      N ell s parameters).symm ⟨retained, discarded⟩)

/-- The error operator family restricted to the discarded-complement fiber
above a fixed retained error molecule. -/
def definition510Equation517ErrorComplementOperators
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526ErrorPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    Definition510Equation517DiscardedComplementFiber
        N ell parameters retained.1 → Definition57LinearOperator X :=
  fun discarded ↦ pairOperators
    ((definition510Equation517ErrorPairFiberEquiv
      N ell s parameters).symm ⟨retained, discarded⟩)

/-- Pointwise summability of the regular sigma family, transported from the
pair family through the exact pair-to-fiber equivalence.  This is the Fubini
premise used below; it is a theorem rather than an independent assumption. -/
theorem definition510Equation517_regularSigmaPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526RegularPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun fiber :
        Σ retained : Definition510Equation517RegularRetainedIndex
            N ell s parameters,
          Definition510Equation517DiscardedComplementFiber
            N ell parameters retained.1 ↦
        pairOperators
          ((definition510Equation517RegularPairFiberEquiv
            N ell s parameters).symm fiber)) := by
  intro f z
  exact (definition510Equation517RegularPairFiberEquiv
    N ell s parameters).symm.summable_iff.mpr
      (pairPointwiseSummable f z)

/-- Pointwise summability of the error sigma family, transported through
the exact error pair-to-fiber equivalence. -/
theorem definition510Equation517_errorSigmaPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526ErrorPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun fiber :
        Σ retained : Definition510Equation517ErrorRetainedIndex
            N ell s parameters,
          Definition510Equation517DiscardedComplementFiber
            N ell parameters retained.1 ↦
        pairOperators
          ((definition510Equation517ErrorPairFiberEquiv
            N ell s parameters).symm fiber)) := by
  intro f z
  exact (definition510Equation517ErrorPairFiberEquiv
    N ell s parameters).symm.summable_iff.mpr
      (pairPointwiseSummable f z)

/-- The sole additional boundary needed to collapse the regular
complementary fiber to a prescribed retained-only operator family.

For each retained `M`, it identifies the pointwise `tsum` over all admissible
complements `M'` with the prescribed operator value.  Inner convergence,
outer convergence, and Fubini are consequences of pair-family summability
and are not stored here. -/
structure Definition510Equation517RegularFiberCollapseBoundary
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526RegularPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (retainedOperators : Definition510Equation517RegularRetainedIndex
      N ell s parameters → Definition57LinearOperator X) : Prop where
  complementaryTsum_eq : ∀ retained f z,
    (∑' discarded,
      definition510Equation517RegularComplementOperators
        pairOperators retained discarded f z) =
      retainedOperators retained f z

/-- The corresponding conditional collapse boundary for the exact
`F_Lambda^err` branch.  It changes only the complementary `M'` fiber, does
not discard or weaken the error representative predicate, and stores no
independent convergence premise. -/
structure Definition510Equation517ErrorFiberCollapseBoundary
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526ErrorPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (retainedOperators : Definition510Equation517ErrorRetainedIndex
      N ell s parameters → Definition57LinearOperator X) : Prop where
  complementaryTsum_eq : ∀ retained f z,
    (∑' discarded,
      definition510Equation517ErrorComplementOperators
        pairOperators retained discarded f z) =
      retainedOperators retained f z

/-- Every regular discarded-complement fiber is pointwise summable, by
`Summable.sigma_factor` applied to the transported sigma family. -/
theorem definition510Equation517_regularComplementPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526RegularPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (retained : Definition510Equation517RegularRetainedIndex
      N ell s parameters) :
    Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation517RegularComplementOperators
        pairOperators retained) := by
  intro f z
  exact (definition510Equation517_regularSigmaPointwiseSummable
    pairOperators pairPointwiseSummable f z).sigma_factor retained

namespace Definition510Equation517RegularFiberCollapseBoundary

/-- The prescribed regular retained family is pointwise summable.  The
outer sigma series is summable by `Summable.sigma`, and the boundary rewrites
its inner `tsum` to the retained operator value. -/
theorem retainedPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    {pairOperators : Definition510Equation526RegularPairIndex
      N ell s parameters → Definition57LinearOperator X}
    {retainedOperators : Definition510Equation517RegularRetainedIndex
      N ell s parameters → Definition57LinearOperator X}
    (boundary : Definition510Equation517RegularFiberCollapseBoundary
      pairOperators retainedOperators)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    Definition57PointwiseSummableLinearOperatorFamily retainedOperators := by
  intro f z
  exact (definition510Equation517_regularSigmaPointwiseSummable
      pairOperators pairPointwiseSummable f z).sigma.congr
    (fun retained ↦ boundary.complementaryTsum_eq retained f z)

end Definition510Equation517RegularFiberCollapseBoundary

/-- Every error discarded-complement fiber is pointwise summable, derived
from the transported sigma family. -/
theorem definition510Equation517_errorComplementPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526ErrorPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (retained : Definition510Equation517ErrorRetainedIndex
      N ell s parameters) :
    Definition57PointwiseSummableLinearOperatorFamily
      (definition510Equation517ErrorComplementOperators
        pairOperators retained) := by
  intro f z
  exact (definition510Equation517_errorSigmaPointwiseSummable
    pairOperators pairPointwiseSummable f z).sigma_factor retained

namespace Definition510Equation517ErrorFiberCollapseBoundary

/-- The prescribed error retained family is pointwise summable, derived from
the sigma family and the pointwise complementary collapse identity. -/
theorem retainedPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    {pairOperators : Definition510Equation526ErrorPairIndex
      N ell s parameters → Definition57LinearOperator X}
    {retainedOperators : Definition510Equation517ErrorRetainedIndex
      N ell s parameters → Definition57LinearOperator X}
    (boundary : Definition510Equation517ErrorFiberCollapseBoundary
      pairOperators retainedOperators)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    Definition57PointwiseSummableLinearOperatorFamily retainedOperators := by
  intro f z
  exact (definition510Equation517_errorSigmaPointwiseSummable
      pairOperators pairPointwiseSummable f z).sigma.congr
    (fun retained ↦ boundary.complementaryTsum_eq retained f z)

end Definition510Equation517ErrorFiberCollapseBoundary

/-! ## Exact reindexing and conditional fiber collapse -/

/-- Exact pointwise operator-series reindexing of the regular pair branch to
the sigma type `Σ M, Complement(M)`.  The sigma Fubini premise is derived
from the displayed pair-family pointwise convergence. -/
theorem definition510Equation517_regularPairOperatorSeries_eq_sigma
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526RegularPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (f : Definition57Function X) (z : X) :
    definition57LinearOperatorSeries
        pairOperators pairPointwiseSummable f z =
      ∑' retained : Definition510Equation517RegularRetainedIndex
          N ell s parameters,
        ∑' discarded : Definition510Equation517DiscardedComplementFiber
            N ell parameters retained.1,
          definition510Equation517RegularComplementOperators
            pairOperators retained discarded f z := by
  let reindex := definition510Equation517RegularPairFiberEquiv
    N ell s parameters
  calc
    definition57LinearOperatorSeries
        pairOperators pairPointwiseSummable f z =
        ∑' pair, pairOperators pair f z := rfl
    _ = ∑' fiber, pairOperators (reindex.symm fiber) f z :=
      (reindex.symm.tsum_eq (fun pair ↦ pairOperators pair f z)).symm
    _ = ∑' retained,
          ∑' discarded,
            pairOperators (reindex.symm ⟨retained, discarded⟩) f z :=
      (definition510Equation517_regularSigmaPointwiseSummable
        pairOperators pairPointwiseSummable f z).tsum_sigma
    _ = ∑' retained,
          ∑' discarded,
            definition510Equation517RegularComplementOperators
              pairOperators retained discarded f z := by
      rfl

/-- Exact pointwise operator-series reindexing of the error pair branch to
its retained/error sigma carrier. -/
theorem definition510Equation517_errorPairOperatorSeries_eq_sigma
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526ErrorPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (f : Definition57Function X) (z : X) :
    definition57LinearOperatorSeries
        pairOperators pairPointwiseSummable f z =
      ∑' retained : Definition510Equation517ErrorRetainedIndex
          N ell s parameters,
        ∑' discarded : Definition510Equation517DiscardedComplementFiber
            N ell parameters retained.1,
          definition510Equation517ErrorComplementOperators
            pairOperators retained discarded f z := by
  let reindex := definition510Equation517ErrorPairFiberEquiv
    N ell s parameters
  calc
    definition57LinearOperatorSeries
        pairOperators pairPointwiseSummable f z =
        ∑' pair, pairOperators pair f z := rfl
    _ = ∑' fiber, pairOperators (reindex.symm fiber) f z :=
      (reindex.symm.tsum_eq (fun pair ↦ pairOperators pair f z)).symm
    _ = ∑' retained,
          ∑' discarded,
            pairOperators (reindex.symm ⟨retained, discarded⟩) f z :=
      (definition510Equation517_errorSigmaPointwiseSummable
        pairOperators pairPointwiseSummable f z).tsum_sigma
    _ = ∑' retained,
          ∑' discarded,
            definition510Equation517ErrorComplementOperators
              pairOperators retained discarded f z := by
      rfl

/-- Conditional collapse of the exact regular pair branch to a series whose
index is only the retained exact `F_Lambda` representative. -/
theorem definition510Equation517_regularPairOperatorSeries_eq_retained
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526RegularPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (retainedOperators : Definition510Equation517RegularRetainedIndex
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (boundary : Definition510Equation517RegularFiberCollapseBoundary
      pairOperators retainedOperators) :
    definition57LinearOperatorSeries
        pairOperators pairPointwiseSummable =
      definition57LinearOperatorSeries retainedOperators
        (boundary.retainedPointwiseSummable pairPointwiseSummable) := by
  apply LinearMap.ext
  intro f
  funext z
  calc
    definition57LinearOperatorSeries
        pairOperators pairPointwiseSummable f z =
        ∑' retained,
          ∑' discarded,
            definition510Equation517RegularComplementOperators
              pairOperators retained discarded f z :=
      definition510Equation517_regularPairOperatorSeries_eq_sigma
        pairOperators pairPointwiseSummable f z
    _ = ∑' retained, retainedOperators retained f z := by
      apply tsum_congr
      intro retained
      exact boundary.complementaryTsum_eq retained f z
    _ = definition57LinearOperatorSeries retainedOperators
        (boundary.retainedPointwiseSummable pairPointwiseSummable) f z := rfl

/-- Conditional collapse of the exact error pair branch to a series whose
index is only the retained exact `F_Lambda^err` representative. -/
theorem definition510Equation517_errorPairOperatorSeries_eq_retained
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526ErrorPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (retainedOperators : Definition510Equation517ErrorRetainedIndex
      N ell s parameters → Definition57LinearOperator X)
    (pairPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators)
    (boundary : Definition510Equation517ErrorFiberCollapseBoundary
      pairOperators retainedOperators) :
    definition57LinearOperatorSeries
        pairOperators pairPointwiseSummable =
      definition57LinearOperatorSeries retainedOperators
        (boundary.retainedPointwiseSummable pairPointwiseSummable) := by
  apply LinearMap.ext
  intro f
  funext z
  calc
    definition57LinearOperatorSeries
        pairOperators pairPointwiseSummable f z =
        ∑' retained,
          ∑' discarded,
            definition510Equation517ErrorComplementOperators
              pairOperators retained discarded f z :=
      definition510Equation517_errorPairOperatorSeries_eq_sigma
        pairOperators pairPointwiseSummable f z
    _ = ∑' retained, retainedOperators retained f z := by
      apply tsum_congr
      intro retained
      exact boundary.complementaryTsum_eq retained f z
    _ = definition57LinearOperatorSeries retainedOperators
        (boundary.retainedPointwiseSummable pairPointwiseSummable) f z := rfl

/-! ## Combined retained-only identity toward equation (5.17) -/

/-- The pre-collapse source series from equations (5.25) and (5.26) becomes
a sum indexed only by retained regular and retained error representatives,
conditional on the two exact complementary-fiber collapse boundaries.

This theorem has the retained-only index shape displayed in equation (5.17),
but remains conditional on the source/pair term compatibility, both global
bijection boundaries, source pointwise convergence, and both per-retained
complementary operator identities.  The inner, sigma, and retained-family
convergence facts are derived from source convergence.  The theorem is
therefore not named as the full physical equation (5.17). -/
theorem
    definition510Equation517_sourceOperatorSeries_eq_retainedRegular_add_error
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {X : Type*}
    (equation525 : Definition510Equation525BijectionBoundary
      N ell s parameters s_le_N)
    (equation526 : Definition510Equation526BijectionBoundary
      N ell s parameters s_le_N equation525)
    (sourceOperators : Definition510Equation525SourceIndex
      N ell s parameters s_le_N → Definition57LinearOperator X)
    (pairOperators : Definition510Equation526PairIndex
      N ell s parameters → Definition57LinearOperator X)
    (compatible : ∀ source,
      sourceOperators source =
        pairOperators (definition510Equation525526Equiv
          equation525 equation526 source))
    (sourcePointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators)
    (regularRetainedOperators :
      Definition510Equation517RegularRetainedIndex
        N ell s parameters → Definition57LinearOperator X)
    (errorRetainedOperators :
      Definition510Equation517ErrorRetainedIndex
        N ell s parameters → Definition57LinearOperator X)
    (regularBoundary :
      Definition510Equation517RegularFiberCollapseBoundary
        (fun regular ↦ pairOperators regular.1)
        regularRetainedOperators)
    (errorBoundary :
      Definition510Equation517ErrorFiberCollapseBoundary
        (fun error ↦ pairOperators error.1)
        errorRetainedOperators) :
    definition57LinearOperatorSeries
        sourceOperators sourcePointwiseSummable =
      definition57LinearOperatorSeries regularRetainedOperators
          (regularBoundary.retainedPointwiseSummable
            (definition510Equation517_regularPointwiseSummable pairOperators
              (definition510Equation517_pairPointwiseSummable
                equation525 equation526 sourceOperators pairOperators
                  compatible sourcePointwiseSummable))) +
        definition57LinearOperatorSeries errorRetainedOperators
          (errorBoundary.retainedPointwiseSummable
            (definition510Equation517_errorPointwiseSummable pairOperators
              (definition510Equation517_pairPointwiseSummable
                equation525 equation526 sourceOperators pairOperators
                  compatible sourcePointwiseSummable))) := by
  let pairPointwiseSummable :=
    definition510Equation517_pairPointwiseSummable
      equation525 equation526 sourceOperators pairOperators
        compatible sourcePointwiseSummable
  let regularPointwiseSummable :=
    definition510Equation517_regularPointwiseSummable
      pairOperators pairPointwiseSummable
  let errorPointwiseSummable :=
    definition510Equation517_errorPointwiseSummable
      pairOperators pairPointwiseSummable
  calc
    definition57LinearOperatorSeries
        sourceOperators sourcePointwiseSummable =
        definition57LinearOperatorSeries
            (fun regular : Definition510Equation526RegularPairIndex
              N ell s parameters ↦ pairOperators regular.1)
            regularPointwiseSummable +
          definition57LinearOperatorSeries
            (fun error : Definition510Equation526ErrorPairIndex
              N ell s parameters ↦ pairOperators error.1)
            errorPointwiseSummable :=
      definition510Equation517_sourceOperatorSeries_eq_pairRegular_add_pairError
        equation525 equation526 sourceOperators pairOperators compatible
          sourcePointwiseSummable
    _ = definition57LinearOperatorSeries regularRetainedOperators
          (regularBoundary.retainedPointwiseSummable
            regularPointwiseSummable) +
        definition57LinearOperatorSeries errorRetainedOperators
          (errorBoundary.retainedPointwiseSummable
            errorPointwiseSummable) := by
      rw [definition510Equation517_regularPairOperatorSeries_eq_retained
          (fun regular ↦ pairOperators regular.1)
          regularRetainedOperators regularPointwiseSummable regularBoundary,
        definition510Equation517_errorPairOperatorSeries_eq_retained
          (fun error ↦ pairOperators error.1)
          errorRetainedOperators errorPointwiseSummable errorBoundary]

/-! ## Pointwise operator lifting of Definition 1.6(7) -/

/-- Under the pointwise operator lifting of scalar Definition 1.6(7), a
retained-only exact-error series is `O_1` of a retained-only majorant series
when domination holds term by term and both displayed families are
pointwise summable.  The fiber collapse theorem does not manufacture either
premise. -/
theorem definition510Equation517_retainedErrorSeries_O1
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (errorOperators majorantOperators :
      Definition510Equation517ErrorRetainedIndex
        N ell s parameters → Definition57LinearOperator X)
    (termwise : ∀ retained,
      Definition16OperatorO1
        (errorOperators retained) (majorantOperators retained))
    (errorPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily errorOperators)
    (majorantPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily majorantOperators) :
    Definition16OperatorO1
      (definition57LinearOperatorSeries
        errorOperators errorPointwiseSummable)
      (definition57LinearOperatorSeries
        majorantOperators majorantPointwiseSummable) :=
  definition16OperatorO1_linearOperatorSeries
    errorOperators majorantOperators termwise
      errorPointwiseSummable majorantPointwiseSummable

/-- The same `O_1` conclusion transported back across the exact error-fiber
collapse.  Thus eliminating the complementary `M'` index does not erase the
Definition-1.6(7) meaning of the error branch.  Termwise domination and
majorant convergence remain explicit inputs. -/
theorem definition510Equation517_errorPairSeries_O1_after_fiberCollapse
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairErrorOperators : Definition510Equation526ErrorPairIndex
      N ell s parameters → Definition57LinearOperator X)
    (retainedErrorOperators retainedMajorantOperators :
      Definition510Equation517ErrorRetainedIndex
        N ell s parameters → Definition57LinearOperator X)
    (pairErrorPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairErrorOperators)
    (collapse : Definition510Equation517ErrorFiberCollapseBoundary
      pairErrorOperators retainedErrorOperators)
    (termwise : ∀ retained,
      Definition16OperatorO1
        (retainedErrorOperators retained)
        (retainedMajorantOperators retained))
    (majorantPointwiseSummable :
      Definition57PointwiseSummableLinearOperatorFamily
        retainedMajorantOperators) :
    Definition16OperatorO1
      (definition57LinearOperatorSeries
        pairErrorOperators pairErrorPointwiseSummable)
      (definition57LinearOperatorSeries
        retainedMajorantOperators majorantPointwiseSummable) := by
  rw [definition510Equation517_errorPairOperatorSeries_eq_retained
    pairErrorOperators retainedErrorOperators
      pairErrorPointwiseSummable collapse]
  exact definition510Equation517_retainedErrorSeries_O1
    retainedErrorOperators retainedMajorantOperators termwise
      (collapse.retainedPointwiseSummable pairErrorPointwiseSummable)
      majorantPointwiseSummable

end

end Boltzmann.HardSphere
