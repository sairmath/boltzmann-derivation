module

public import Boltzmann.HardSphere.ExactPenroseEquation526RegularError

/-!
# Exact operator-series algebra toward equation (5.17)

Equation (5.17) is an identity of operator sums, encoded here as pointwise
`tsum`s of signed operators.  This file isolates the analytic and algebraic
layer of that identity.  A family of Definition-5.7 linear operators is
summed pointwise under an explicit
summability hypothesis for every input function and every phase point.  The
result is proved to be a real linear operator.

The exact carrier equivalences from equations (5.25) and (5.26) then reindex
such an operator series, and the multiplicity-free regular/error equivalence
splits it into pair-indexed regular and error branches.  These branches are
the precursors of the two sums displayed in Proposition 5.10: their indices
still contain the complementary discarded molecule `M'`.  Collapsing that
fiber to a sum indexed only by retained `M` requires the complementary
equation-(5.6) identity and is not performed here.

No physical summand compatibility or bijection boundary is constructed in
this file.  Both equation-(5.25)/(5.26) boundaries and equality of the
operator terms across their composite equivalence remain explicit inputs.
In particular, no theorem below is named or documented as the complete
physical equation (5.17).
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-! ## Pointwise sums of real linear operators -/

/-- The exact convergence condition needed to sum a family of
Definition-5.7 operators pointwise: for every input function and every phase
point, the resulting scalar family is summable. -/
def Definition57PointwiseSummableLinearOperatorFamily
    {Index X : Type*}
    (operators : Index → Definition57LinearOperator X) : Prop :=
  ∀ (f : Definition57Function X) (z : X),
    Summable (fun index ↦ operators index f z)

/-- The pointwise sum of a pointwise summable family of Definition-5.7
operators, packaged as a genuine real linear endomorphism. -/
def definition57LinearOperatorSeries
    {Index X : Type*}
    (operators : Index → Definition57LinearOperator X)
    (summable : Definition57PointwiseSummableLinearOperatorFamily operators) :
    Definition57LinearOperator X where
  toFun f := fun z ↦ ∑' index, operators index f z
  map_add' first second := by
    funext z
    change (∑' index, operators index (first + second) z) =
      (∑' index, operators index first z) +
        ∑' index, operators index second z
    calc
      (∑' index, operators index (first + second) z) =
          ∑' index, (operators index first z +
            operators index second z) := by
        apply tsum_congr
        intro index
        exact congrFun ((operators index).map_add first second) z
      _ = (∑' index, operators index first z) +
          ∑' index, operators index second z :=
        (summable first z).tsum_add (summable second z)
  map_smul' scalar f := by
    funext z
    change (∑' index, operators index (scalar • f) z) =
      scalar • (∑' index, operators index f z)
    calc
      (∑' index, operators index (scalar • f) z) =
          ∑' index, scalar • operators index f z := by
        apply tsum_congr
        intro index
        exact congrFun ((operators index).map_smul scalar f) z
      _ = scalar • (∑' index, operators index f z) :=
        (summable f z).tsum_const_smul scalar

@[simp]
theorem definition57LinearOperatorSeries_apply
    {Index X : Type*}
    (operators : Index → Definition57LinearOperator X)
    (summable : Definition57PointwiseSummableLinearOperatorFamily operators)
    (f : Definition57Function X) (z : X) :
    definition57LinearOperatorSeries operators summable f z =
      ∑' index, operators index f z :=
  rfl

/-- Additivity of the pointwise operator series, exposed at the function
level in addition to the linear-map field used in its construction. -/
@[simp]
theorem definition57LinearOperatorSeries_map_add
    {Index X : Type*}
    (operators : Index → Definition57LinearOperator X)
    (summable : Definition57PointwiseSummableLinearOperatorFamily operators)
    (first second : Definition57Function X) :
    definition57LinearOperatorSeries operators summable (first + second) =
      definition57LinearOperatorSeries operators summable first +
        definition57LinearOperatorSeries operators summable second :=
  (definition57LinearOperatorSeries operators summable).map_add first second

/-- Real homogeneity of the pointwise operator series, exposed at the
function level. -/
@[simp]
theorem definition57LinearOperatorSeries_map_smul
    {Index X : Type*}
    (operators : Index → Definition57LinearOperator X)
    (summable : Definition57PointwiseSummableLinearOperatorFamily operators)
    (scalar : ℝ) (f : Definition57Function X) :
    definition57LinearOperatorSeries operators summable (scalar • f) =
      scalar • definition57LinearOperatorSeries operators summable f :=
  (definition57LinearOperatorSeries operators summable).map_smul scalar f

/-! ## Definition 1.6(7) operator domination -/

/-- The pointwise operator lifting of the notation `O₁(A)` from Definition
1.6(7): the absolute value of the error operator applied to `f` is bounded
pointwise by the majorant operator applied to `|f|`.

No separate positivity hypothesis is part of this definition.  Positivity
of the displayed majorant value follows whenever the inequality holds. -/
def Definition16OperatorO1 {X : Type*}
    (error majorant : Definition57LinearOperator X) : Prop :=
  ∀ (f : Definition57Function X) (z : X),
    |error f z| ≤ majorant (fun z0 ↦ |f z0|) z

/-- The Definition-1.6(7) domination relation has the same pointwise shape
as the unsigned domination property later used in equation (5.12). -/
theorem definition16OperatorO1_iff_definition57Equation512
    {X : Type*} (error majorant : Definition57LinearOperator X) :
    Definition16OperatorO1 error majorant ↔
      Definition57Equation512 error majorant :=
  Iff.rfl

/-- Scalar triangle/comparison inequality for two corresponding summable
series.  The majorant is not assumed nonnegative separately: termwise
domination forces every one of its displayed values to be nonnegative. -/
theorem definition16_abs_tsum_le_tsum_of_summable_majorant
    {Index : Type*} (errors majorants : Index → ℝ)
    (errorSummable : Summable errors)
    (majorantSummable : Summable majorants)
    (dominated : ∀ index, |errors index| ≤ majorants index) :
    |(∑' index, errors index)| ≤ ∑' index, majorants index := by
  simpa [Real.norm_eq_abs] using
    errorSummable.hasSum.norm_le_of_bounded
      majorantSummable.hasSum dominated

/-- A pointwise summable series of error operators is `O₁` of the
corresponding pointwise summable series of majorant operators whenever this
holds term by term.  Both convergence families are explicit; no positivity
or order-preservation property of the majorant operators is added. -/
theorem definition16OperatorO1_linearOperatorSeries
    {Index X : Type*}
    (errorOperators majorantOperators :
      Index → Definition57LinearOperator X)
    (termwise : ∀ index,
      Definition16OperatorO1
        (errorOperators index) (majorantOperators index))
    (errorSummable :
      Definition57PointwiseSummableLinearOperatorFamily errorOperators)
    (majorantSummable :
      Definition57PointwiseSummableLinearOperatorFamily majorantOperators) :
    Definition16OperatorO1
      (definition57LinearOperatorSeries errorOperators errorSummable)
      (definition57LinearOperatorSeries
        majorantOperators majorantSummable) := by
  intro f z
  change |(∑' index, errorOperators index f z)| ≤
    ∑' index, majorantOperators index (fun z0 ↦ |f z0|) z
  exact definition16_abs_tsum_le_tsum_of_summable_majorant
    (fun index ↦ errorOperators index f z)
    (fun index ↦ majorantOperators index (fun z0 ↦ |f z0|) z)
    (errorSummable f z)
    (majorantSummable (fun z0 ↦ |f z0|) z)
    (fun index ↦ termwise index f z)

/-! ## Exact reindexing through equations (5.25) and (5.26) -/

/-- Pointwise summability transports from the source carrier in (5.25) to
the retained/discarded pair carrier in (5.26), provided the corresponding
operator terms are equal.  This compatibility is the physical input not
proved by the carrier equivalences themselves. -/
theorem definition510Equation517_pairPointwiseSummable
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
    (sourceSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators) :
    Definition57PointwiseSummableLinearOperatorFamily pairOperators := by
  intro f z
  let reindex := definition510Equation525526Equiv equation525 equation526
  have composedSummable :
      Summable (fun source ↦ pairOperators (reindex source) f z) :=
    (sourceSummable f z).congr (fun source ↦
      by
        simpa [reindex] using congrArg
          (fun operator : Definition57LinearOperator X ↦ operator f z)
          (compatible source))
  exact reindex.summable_iff.mp composedSummable

/-- Exact equality of the operator series before (5.25) and after (5.26).
It is conditional only on the two explicit bijection boundaries, pointwise
summability, and equality of corresponding operator terms. -/
theorem definition510Equation517_reindexedOperatorSeries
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
    (sourceSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators) :
    definition57LinearOperatorSeries sourceOperators sourceSummable =
      definition57LinearOperatorSeries pairOperators
        (definition510Equation517_pairPointwiseSummable
          equation525 equation526 sourceOperators pairOperators
          compatible sourceSummable) := by
  apply LinearMap.ext
  intro f
  funext z
  let reindex := definition510Equation525526Equiv equation525 equation526
  calc
    definition57LinearOperatorSeries sourceOperators sourceSummable f z =
        ∑' source, sourceOperators source f z := rfl
    _ = ∑' source, pairOperators (reindex source) f z := by
      apply tsum_congr
      intro source
      simpa [reindex] using congrArg
        (fun operator : Definition57LinearOperator X ↦ operator f z)
        (compatible source)
    _ = ∑' pair, pairOperators pair f z :=
      reindex.tsum_eq (fun pair ↦ pairOperators pair f z)
    _ = definition57LinearOperatorSeries pairOperators
        (definition510Equation517_pairPointwiseSummable
          equation525 equation526 sourceOperators pairOperators
          compatible sourceSummable) f z := rfl

/-! ## The multiplicity-free regular/error operator split -/

/-- Pointwise summability of the regular restriction follows from
pointwise summability on the untagged equation-(5.26) pair carrier. -/
theorem definition510Equation517_regularPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PairIndex
      N ell s parameters → Definition57LinearOperator X)
    (pairSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun regular : Definition510Equation526RegularPairIndex
        N ell s parameters ↦ pairOperators regular.1) := by
  intro f z
  exact
    ((definition510Equation526_pairSummable_iff_regular_error
      (fun pair ↦ pairOperators pair f z)).mp (pairSummable f z)).1

/-- Pointwise summability of the error restriction follows from pointwise
summability on the untagged equation-(5.26) pair carrier. -/
theorem definition510Equation517_errorPointwiseSummable
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PairIndex
      N ell s parameters → Definition57LinearOperator X)
    (pairSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    Definition57PointwiseSummableLinearOperatorFamily
      (fun error : Definition510Equation526ErrorPairIndex
        N ell s parameters ↦ pairOperators error.1) := by
  intro f z
  exact
    ((definition510Equation526_pairSummable_iff_regular_error
      (fun pair ↦ pairOperators pair f z)).mp (pairSummable f z)).2

/-- The exact multiplicity-free regular/error decomposition at the operator
level.  The two branch series are indexed by subtypes of the literal
equation-(5.26) pair carrier, so no retained/discarded pair is duplicated
across the branches. -/
theorem definition510Equation517_pairOperatorSeries_eq_regular_add_error
    {N ell s : ℕ} {parameters : Definition57Parameters} {X : Type*}
    (pairOperators : Definition510Equation526PairIndex
      N ell s parameters → Definition57LinearOperator X)
    (pairSummable :
      Definition57PointwiseSummableLinearOperatorFamily pairOperators) :
    definition57LinearOperatorSeries pairOperators pairSummable =
      definition57LinearOperatorSeries
          (fun regular : Definition510Equation526RegularPairIndex
            N ell s parameters ↦ pairOperators regular.1)
          (definition510Equation517_regularPointwiseSummable
            pairOperators pairSummable) +
        definition57LinearOperatorSeries
          (fun error : Definition510Equation526ErrorPairIndex
            N ell s parameters ↦ pairOperators error.1)
          (definition510Equation517_errorPointwiseSummable
            pairOperators pairSummable) := by
  apply LinearMap.ext
  intro f
  funext z
  exact definition510Equation526_tsum_eq_regular_add_error
    (fun pair ↦ pairOperators pair f z) (pairSummable f z)

/-- The pre-collapse operator-series algebra toward equation (5.17): after
exact reindexing through (5.25) and (5.26), the source series is the sum of
its pair-indexed regular and error branches.  Physical identification of the
terms is deliberately the explicit `compatible` hypothesis.  The conclusion
is not yet the retained-only indexing printed in Proposition 5.10. -/
theorem
    definition510Equation517_sourceOperatorSeries_eq_pairRegular_add_pairError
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
    (sourceSummable :
      Definition57PointwiseSummableLinearOperatorFamily sourceOperators) :
    definition57LinearOperatorSeries sourceOperators sourceSummable =
      definition57LinearOperatorSeries
          (fun regular : Definition510Equation526RegularPairIndex
            N ell s parameters ↦ pairOperators regular.1)
          (definition510Equation517_regularPointwiseSummable pairOperators
            (definition510Equation517_pairPointwiseSummable
              equation525 equation526 sourceOperators pairOperators
              compatible sourceSummable)) +
        definition57LinearOperatorSeries
          (fun error : Definition510Equation526ErrorPairIndex
            N ell s parameters ↦ pairOperators error.1)
          (definition510Equation517_errorPointwiseSummable pairOperators
            (definition510Equation517_pairPointwiseSummable
              equation525 equation526 sourceOperators pairOperators
              compatible sourceSummable)) := by
  let pairSummable := definition510Equation517_pairPointwiseSummable
    equation525 equation526 sourceOperators pairOperators
      compatible sourceSummable
  calc
    definition57LinearOperatorSeries sourceOperators sourceSummable =
        definition57LinearOperatorSeries pairOperators pairSummable :=
      definition510Equation517_reindexedOperatorSeries
        equation525 equation526 sourceOperators pairOperators
          compatible sourceSummable
    _ = definition57LinearOperatorSeries
          (fun regular : Definition510Equation526RegularPairIndex
            N ell s parameters ↦ pairOperators regular.1)
          (definition510Equation517_regularPointwiseSummable
            pairOperators pairSummable) +
        definition57LinearOperatorSeries
          (fun error : Definition510Equation526ErrorPairIndex
            N ell s parameters ↦ pairOperators error.1)
          (definition510Equation517_errorPointwiseSummable
            pairOperators pairSummable) :=
      definition510Equation517_pairOperatorSeries_eq_regular_add_error
        pairOperators pairSummable

end

end Boltzmann.HardSphere
