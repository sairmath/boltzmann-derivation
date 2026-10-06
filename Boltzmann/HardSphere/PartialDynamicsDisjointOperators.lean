module

public import Boltzmann.HardSphere.ClusterExpansion
public import Boltzmann.HardSphere.PartialDynamicsDisjoint
public import Boltzmann.HardSphere.PenroseOperatorRegrouping

/-!
# Fiber-sum operators for disjoint partial dynamics

The coordinate maps of two disjoint extended partial flows commute, but the
corresponding signed real fiber sums can be interchanged only after a Fubini
condition has been supplied.  This file makes that analytic boundary
explicit.

For arbitrary maps `first second : X → X`, applying the `second` fiber-sum
operator to a density and then the `first` fiber-sum operator produces an
iterated fiber indexed by

`Σ middle ∈ first ⁻¹(output), second ⁻¹(middle)`.

This carrier is exactly equivalent to the fiber of `first ∘ second`.  Under
summability of the inner, outer, composed, and sigma-indexed series, the
iterated operator is therefore the operator of `first ∘ second`.  Notice the
composition direction: operator application `S_first (S_second f)` matches
the point map `first ∘ second`.

The final specialization combines this theorem with the already proved
coordinate commutation of extended partial flows on disjoint particle
subsets.  No fiber finiteness or summability is inferred from disjointness.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-! ## Exact carrier equivalence for a composed flow fiber -/

/-- The literal two-stage fiber: a preimage `middle` of `output` under
`first`, followed by a preimage of `middle` under `second`. -/
abbrev Definition55IteratedFlowPreimage {X : Type*}
    (first second : X → X) (output : X) :=
  Σ middle : Definition55FlowPreimage first output,
    Definition55FlowPreimage second middle.1

/-- The two-stage fiber is carrier-exactly equivalent to the fiber of the
composed point map `first ∘ second`. -/
def definition55IteratedFlowPreimageEquivComp {X : Type*}
    (first second : X → X) (output : X) :
    Definition55IteratedFlowPreimage first second output ≃
      Definition55FlowPreimage (first ∘ second) output where
  toFun pair := ⟨pair.2.1, by
    change first (second pair.2.1) = output
    rw [pair.2.2]
    exact pair.1.2⟩
  invFun input :=
    ⟨⟨second input.1, input.2⟩, ⟨input.1, rfl⟩⟩
  left_inv pair := by
    rcases pair with ⟨middle, input⟩
    rcases middle with ⟨middle, hmiddle⟩
    rcases input with ⟨input, hinput⟩
    dsimp at hinput ⊢
    subst middle
    rfl
  right_inv input := by
    apply Subtype.ext
    rfl

@[simp]
theorem definition55IteratedFlowPreimageEquivComp_apply_val
    {X : Type*} (first second : X → X) (output : X)
    (pair : Definition55IteratedFlowPreimage first second output) :
    (definition55IteratedFlowPreimageEquivComp
      first second output pair).1 = pair.2.1 :=
  rfl

@[simp]
theorem definition55IteratedFlowPreimageEquivComp_symm_middle
    {X : Type*} (first second : X → X) (output : X)
    (input : Definition55FlowPreimage (first ∘ second) output) :
    ((definition55IteratedFlowPreimageEquivComp
      first second output).symm input).1.1 = second input.1 :=
  rfl

@[simp]
theorem definition55IteratedFlowPreimageEquivComp_symm_input
    {X : Type*} (first second : X → X) (output : X)
    (input : Definition55FlowPreimage (first ∘ second) output) :
    ((definition55IteratedFlowPreimageEquivComp
      first second output).symm input).2.1 = input.1 :=
  rfl

/-! ## Explicit fixed-density summability and Fubini data -/

/-- Every convergence premise needed to identify one iterated signed real
fiber sum with the fiber sum of `first ∘ second`.

`secondSummable` defines the inner operator, `firstAfterSecondSummable`
defines the outer operator, `composedSummable` defines the comparison
operator, and `sigmaSummable` is the Fubini premise that permits flattening
the two sums. -/
structure Definition55FlowCompositionSummability {X : Type*}
    (first second : X → X) (f : X → ℝ) : Prop where
  secondSummable : Definition55FlowFiberSummable second f
  firstAfterSecondSummable : Definition55FlowFiberSummable first
    (definition55FlowOperator second f secondSummable)
  composedSummable : Definition55FlowFiberSummable (first ∘ second) f
  sigmaSummable : ∀ output : X,
    Summable (fun pair :
      Definition55IteratedFlowPreimage first second output => f pair.2.1)

/-- Exact composition of two signed real fiber-sum operators for one input
density.  The operator applied on the outside is `first`, so the composed
point map is literally `first ∘ second`. -/
theorem definition55FlowOperator_comp
    {X : Type*} (first second : X → X) (f : X → ℝ)
    (summability : Definition55FlowCompositionSummability first second f) :
    definition55FlowOperator first
        (definition55FlowOperator second f summability.secondSummable)
        summability.firstAfterSecondSummable =
      definition55FlowOperator (first ∘ second) f
        summability.composedSummable := by
  funext output
  rw [definition55FlowOperator_eq_tsum,
    definition55FlowOperator_eq_tsum]
  calc
    (∑' middle : Definition55FlowPreimage first output,
        ∑' input : Definition55FlowPreimage second middle.1,
          f input.1) =
        ∑' pair : Definition55IteratedFlowPreimage first second output,
          f pair.2.1 :=
      (summability.sigmaSummable output).tsum_sigma.symm
    _ = ∑' input : Definition55FlowPreimage (first ∘ second) output,
          f input.1 :=
      (definition55IteratedFlowPreimageEquivComp
        first second output).tsum_eq (fun input => f input.1)

/-- Equal point maps give equal fiber-sum operators whenever both displayed
series are explicitly summable. -/
theorem definition55FlowOperator_eq_of_flow_eq
    {X : Type*} {first second : X → X} (hflow : first = second)
    (f : X → ℝ)
    (firstSummable : Definition55FlowFiberSummable first f)
    (secondSummable : Definition55FlowFiberSummable second f) :
    definition55FlowOperator first f firstSummable =
      definition55FlowOperator second f secondSummable := by
  subst second
  rfl

/-- Fixed-density commutation of two fiber-sum operators.  Separate Fubini
and summability packages are required in the two composition orders. -/
theorem definition55FlowOperators_commute
    {X : Type*} (first second : X → X) (f : X → ℝ)
    (hcommute : first ∘ second = second ∘ first)
    (firstSecond :
      Definition55FlowCompositionSummability first second f)
    (secondFirst :
      Definition55FlowCompositionSummability second first f) :
    definition55FlowOperator first
        (definition55FlowOperator second f firstSecond.secondSummable)
        firstSecond.firstAfterSecondSummable =
      definition55FlowOperator second
        (definition55FlowOperator first f secondFirst.secondSummable)
        secondFirst.firstAfterSecondSummable := by
  calc
    definition55FlowOperator first
        (definition55FlowOperator second f firstSecond.secondSummable)
        firstSecond.firstAfterSecondSummable =
      definition55FlowOperator (first ∘ second) f
        firstSecond.composedSummable :=
      definition55FlowOperator_comp first second f firstSecond
    _ = definition55FlowOperator (second ∘ first) f
        secondFirst.composedSummable :=
      definition55FlowOperator_eq_of_flow_eq hcommute f
        firstSecond.composedSummable secondFirst.composedSummable
    _ = definition55FlowOperator second
        (definition55FlowOperator first f secondFirst.secondSummable)
        secondFirst.firstAfterSecondSummable :=
      (definition55FlowOperator_comp second first f secondFirst).symm

/-! ## Honest linear operators under universal summability -/

/-- Universal convergence of a flow's real fiber sums.  This strong premise
is required to turn `definition55FlowOperator` into an endomorphism on all
real-valued functions; it is not asserted for any physical flow here. -/
def Definition55FlowUniversallySummable {X : Type*}
    (flow : X → X) : Prop :=
  ∀ f : X → ℝ, Definition55FlowFiberSummable flow f

/-- Universal Fubini premise for the ordered pair `(first, second)`. -/
def Definition55FlowCompositionUniversallyFubini {X : Type*}
    (first second : X → X) : Prop :=
  ∀ (f : X → ℝ) (output : X),
    Summable (fun pair :
      Definition55IteratedFlowPreimage first second output => f pair.2.1)

/-- Universal summability yields an honest real linear fiber-sum operator. -/
def definition55FlowLinearOperator {X : Type*}
    (flow : X → X) (summable : Definition55FlowUniversallySummable flow) :
    Definition57LinearOperator X where
  toFun f := definition55FlowOperator flow f (summable f)
  map_add' first second := by
    funext output
    change (∑' input : Definition55FlowPreimage flow output,
        (first + second) input.1) =
      (∑' input : Definition55FlowPreimage flow output, first input.1) +
        ∑' input : Definition55FlowPreimage flow output, second input.1
    simpa only [Pi.add_apply] using
      (summable first output).tsum_add (summable second output)
  map_smul' scalar f := by
    funext output
    change (∑' input : Definition55FlowPreimage flow output,
        (scalar • f) input.1) =
      scalar • ∑' input : Definition55FlowPreimage flow output, f input.1
    simpa only [Pi.smul_apply, smul_eq_mul] using
      (summable f output).tsum_const_smul scalar

@[simp]
theorem definition55FlowLinearOperator_apply
    {X : Type*} (flow : X → X)
    (summable : Definition55FlowUniversallySummable flow)
    (f : X → ℝ) (output : X) :
    definition55FlowLinearOperator flow summable f output =
      definition55FlowOperator flow f (summable f) output :=
  rfl

/-- Universal hypotheses specialize to the exact fixed-density package. -/
theorem definition55FlowCompositionSummabilityOfUniversal
    {X : Type*} (first second : X → X) (f : X → ℝ)
    (firstSummable : Definition55FlowUniversallySummable first)
    (secondSummable : Definition55FlowUniversallySummable second)
    (composedSummable :
      Definition55FlowUniversallySummable (first ∘ second))
    (fubini : Definition55FlowCompositionUniversallyFubini first second) :
    Definition55FlowCompositionSummability first second f where
  secondSummable := secondSummable f
  firstAfterSecondSummable := firstSummable _
  composedSummable := composedSummable f
  sigmaSummable := fubini f

/-- Composition of universally summable fiber sums as literal Definition-5.7
linear operators. -/
theorem definition55FlowLinearOperator_comp
    {X : Type*} (first second : X → X)
    (firstSummable : Definition55FlowUniversallySummable first)
    (secondSummable : Definition55FlowUniversallySummable second)
    (composedSummable :
      Definition55FlowUniversallySummable (first ∘ second))
    (fubini : Definition55FlowCompositionUniversallyFubini first second) :
    (definition55FlowLinearOperator first firstSummable).comp
        (definition55FlowLinearOperator second secondSummable) =
      definition55FlowLinearOperator (first ∘ second) composedSummable := by
  ext f output
  exact congrFun
    (definition55FlowOperator_comp first second f
      (definition55FlowCompositionSummabilityOfUniversal
        first second f firstSummable secondSummable
          composedSummable fubini)) output

/-- Equal point maps induce the same universally summable linear operator;
summability proof terms do not affect the fiber sum. -/
theorem definition55FlowLinearOperator_eq_of_flow_eq
    {X : Type*} {first second : X → X} (hflow : first = second)
    (firstSummable : Definition55FlowUniversallySummable first)
    (secondSummable : Definition55FlowUniversallySummable second) :
    definition55FlowLinearOperator first firstSummable =
      definition55FlowLinearOperator second secondSummable := by
  subst second
  rfl

/-- Commutation of two universally summable fiber-sum linear operators.
Both composed flows and both Fubini orders remain explicit premises. -/
theorem definition55FlowLinearOperators_commute
    {X : Type*} (first second : X → X)
    (hcommute : first ∘ second = second ∘ first)
    (firstSummable : Definition55FlowUniversallySummable first)
    (secondSummable : Definition55FlowUniversallySummable second)
    (firstSecondSummable :
      Definition55FlowUniversallySummable (first ∘ second))
    (secondFirstSummable :
      Definition55FlowUniversallySummable (second ∘ first))
    (firstSecondFubini :
      Definition55FlowCompositionUniversallyFubini first second)
    (secondFirstFubini :
      Definition55FlowCompositionUniversallyFubini second first) :
    Definition57OperatorsCommute
      (definition55FlowLinearOperator first firstSummable)
      (definition55FlowLinearOperator second secondSummable) := by
  unfold Definition57OperatorsCommute
  rw [definition55FlowLinearOperator_comp first second
      firstSummable secondSummable firstSecondSummable firstSecondFubini,
    definition55FlowLinearOperator_comp second first
      secondSummable firstSummable secondFirstSummable secondFirstFubini]
  exact definition55FlowLinearOperator_eq_of_flow_eq hcommute
    firstSecondSummable secondFirstSummable

/-! ## Commutation with invariant multiplication operators -/

/-- A real multiplier is invariant under a point map when its value is
unchanged along every displayed image. -/
def Definition55FunctionInvariantUnder {X : Type*}
    (flow : X → X) (multiplier : X → ℝ) : Prop :=
  ∀ input : X, multiplier (flow input) = multiplier input

/-- A universally summable fiber-sum operator commutes with multiplication
by a flow-invariant function.

For an input in the fiber over `output`, invariance and the fiber equation
identify its multiplier with `multiplier output`.  Pulling that constant
through the signed real `tsum` proves the operator identity. -/
theorem definition55FlowLinearOperator_commutesWithMultiplication
    {X : Type*} (flow : X → X)
    (summable : Definition55FlowUniversallySummable flow)
    (multiplier : X → ℝ)
    (invariant : Definition55FunctionInvariantUnder flow multiplier) :
    Definition57OperatorsCommute
      (definition55FlowLinearOperator flow summable)
      (definition57MultiplicationOperator multiplier) := by
  unfold Definition57OperatorsCommute
  ext f output
  change
    (∑' input : Definition55FlowPreimage flow output,
      multiplier input.1 * f input.1) =
      multiplier output *
        ∑' input : Definition55FlowPreimage flow output, f input.1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro input
  have hmultiplier : multiplier input.1 = multiplier output := by
    exact (invariant input.1).symm.trans (congrArg multiplier input.2)
  rw [hmultiplier]

/-! ## Extended partial flows on disjoint particle subsets -/

/-- A full-configuration function depends only on `selected` coordinates
when equal restrictions to `selected` force equal function values. -/
def Definition51FunctionDependsOnlyOn
    {d N : ℕ} (selected : Definition51ParticleSubset N)
    (function : Definition51FullConfiguration d N → ℝ) : Prop :=
  ∀ first second : Definition51FullConfiguration d N,
    definition51RestrictConfiguration selected first =
        definition51RestrictConfiguration selected second →
      function first = function second

/-- A function depending only on `selected` coordinates is invariant under
an extended partial flow on a disjoint evolved subset. -/
theorem definition51FunctionDependsOnlyOn_extendedPartialFlowMap
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (selected evolved : Definition51ParticleSubset N)
    (hdisjoint : Disjoint selected evolved) (t : ℝ≥0)
    (function : Definition51FullConfiguration d N → ℝ)
    (depends : Definition51FunctionDependsOnlyOn selected function)
    (z0 : Definition51FullConfiguration d N) :
    function (definition51ExtendedPartialFlowMap family evolved t z0) =
      function z0 :=
  depends _ _
    (definition51RestrictConfiguration_extended_of_disjoint
      family selected evolved hdisjoint t z0)

/-- Fixed-density operator commutation for two disjoint extended partial
flows.  Disjointness supplies only point-map commutation; the two complete
summability/Fubini packages are independent hypotheses. -/
theorem definition51ExtendedPartialFlowOperators_commute_of_disjoint
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second) (t : ℝ≥0)
    (f : Definition51FullConfiguration d N → ℝ)
    (firstSecond : Definition55FlowCompositionSummability
      (definition51ExtendedPartialFlowMap family first t)
      (definition51ExtendedPartialFlowMap family second t) f)
    (secondFirst : Definition55FlowCompositionSummability
      (definition51ExtendedPartialFlowMap family second t)
      (definition51ExtendedPartialFlowMap family first t) f) :
    definition55FlowOperator
        (definition51ExtendedPartialFlowMap family first t)
        (definition55FlowOperator
          (definition51ExtendedPartialFlowMap family second t)
          f firstSecond.secondSummable)
        firstSecond.firstAfterSecondSummable =
      definition55FlowOperator
        (definition51ExtendedPartialFlowMap family second t)
        (definition55FlowOperator
          (definition51ExtendedPartialFlowMap family first t)
          f secondFirst.secondSummable)
        secondFirst.firstAfterSecondSummable :=
  definition55FlowOperators_commute
    (definition51ExtendedPartialFlowMap family first t)
    (definition51ExtendedPartialFlowMap family second t) f
    (definition51ExtendedPartialFlowMap_comp_of_disjoint
      family first second hdisjoint t)
    firstSecond secondFirst

/-- Exact Definition-5.7 linear-operator commutation for two disjoint
extended partial flows.  Universal summability of both single flows and both
compositions, together with both Fubini orders, is required explicitly. -/
theorem definition51ExtendedPartialFlowLinearOperators_commute_of_disjoint
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second) (t : ℝ≥0)
    (firstSummable : Definition55FlowUniversallySummable
      (definition51ExtendedPartialFlowMap family first t))
    (secondSummable : Definition55FlowUniversallySummable
      (definition51ExtendedPartialFlowMap family second t))
    (firstSecondSummable : Definition55FlowUniversallySummable
      ((definition51ExtendedPartialFlowMap family first t) ∘
        definition51ExtendedPartialFlowMap family second t))
    (secondFirstSummable : Definition55FlowUniversallySummable
      ((definition51ExtendedPartialFlowMap family second t) ∘
        definition51ExtendedPartialFlowMap family first t))
    (firstSecondFubini : Definition55FlowCompositionUniversallyFubini
      (definition51ExtendedPartialFlowMap family first t)
      (definition51ExtendedPartialFlowMap family second t))
    (secondFirstFubini : Definition55FlowCompositionUniversallyFubini
      (definition51ExtendedPartialFlowMap family second t)
      (definition51ExtendedPartialFlowMap family first t)) :
    Definition57OperatorsCommute
      (definition55FlowLinearOperator
        (definition51ExtendedPartialFlowMap family first t) firstSummable)
      (definition55FlowLinearOperator
        (definition51ExtendedPartialFlowMap family second t)
          secondSummable) :=
  definition55FlowLinearOperators_commute
    (definition51ExtendedPartialFlowMap family first t)
    (definition51ExtendedPartialFlowMap family second t)
    (definition51ExtendedPartialFlowMap_comp_of_disjoint
      family first second hdisjoint t)
    firstSummable secondSummable
    firstSecondSummable secondFirstSummable
    firstSecondFubini secondFirstFubini

/-- A universally summable extended partial-flow operator on `evolved`
commutes with multiplication by every function depending only on disjoint
`selected` coordinates.  Universal summability remains a named premise and
is not derived from coordinate disjointness. -/
theorem definition51ExtendedPartialFlowLinearOperator_commutesWithMultiplication_of_disjoint
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (family : Definition51PartialDynamicsRealization d N epsilon rule)
    (selected evolved : Definition51ParticleSubset N)
    (hdisjoint : Disjoint selected evolved) (t : ℝ≥0)
    (summable : Definition55FlowUniversallySummable
      (definition51ExtendedPartialFlowMap family evolved t))
    (multiplier : Definition51FullConfiguration d N → ℝ)
    (depends : Definition51FunctionDependsOnlyOn selected multiplier) :
    Definition57OperatorsCommute
      (definition55FlowLinearOperator
        (definition51ExtendedPartialFlowMap family evolved t) summable)
      (definition57MultiplicationOperator multiplier) :=
  definition55FlowLinearOperator_commutesWithMultiplication
    (definition51ExtendedPartialFlowMap family evolved t)
    summable multiplier
    (definition51FunctionDependsOnlyOn_extendedPartialFlowMap
      family selected evolved hdisjoint t multiplier depends)

end

end Boltzmann.HardSphere
