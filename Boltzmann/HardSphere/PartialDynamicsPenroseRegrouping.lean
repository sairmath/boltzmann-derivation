module

public import Boltzmann.HardSphere.PartialDynamicsDisjointOperators

/-!
# Partial-dynamics support layer for equation (5.28)

Equation (5.28) regroups an ordered product of component operators into a
retained block, a retained interaction multiplier, and a discarded block.
This file proves the corresponding common-carrier statement for a finite
ordered family of extended partial-flow operators on one
`Definition51FullConfiguration d N`.

The analytic assumptions are kept explicit.  Universal summability of each
component flow does not by itself justify swapping two signed real fiber
sums.  For each distinct pair used in the ordered family, both composed-flow
summability witnesses and both Fubini-order witnesses are supplied.  Together
with disjoint coordinate supports, these data imply the operator
commutation required for the permutation step.

The middle multiplier is required to depend only on a retained particle
subset.  If that subset is disjoint from every discarded component support,
the discarded flow operators commute with the multiplier, so the abstract
ordered regrouping theorem applies.  The conclusion retains the literal
order

`retained ∘ middle ∘ discarded`.

This is not yet the molecule-realized equation (5.28).  A downstream bridge
must identify the indices and supports with the exact C-components of the
base molecule, identify the partial-flow operators and multiplier with the
operators prescribed by equation (5.10), and prove compatibility with the
retained/discarded extraction and rerooting constructions.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-! ## A finite family of component flow operators on one carrier -/

/-- Component supports together with universal summability of their
extended partial-flow fiber sums.  The index type need not itself be finite:
the equation-(5.28) expression uses explicit finite index lists. -/
structure Definition51PartialFlowComponentFamily
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0) (Index : Type*) where
  support : Index → Definition51ParticleSubset N
  universallySummable : ∀ index : Index,
    Definition55FlowUniversallySummable
      (definition51ExtendedPartialFlowMap dynamics (support index) t)

namespace Definition51PartialFlowComponentFamily

/-- The Definition-5.7 linear operator carried by one component support. -/
def operator
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51PartialFlowComponentFamily dynamics t Index)
    (index : Index) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition55FlowLinearOperator
    (definition51ExtendedPartialFlowMap dynamics
      (components.support index) t)
    (components.universallySummable index)

/-- Map an explicit finite ordered index list to its component operators. -/
def operators
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51PartialFlowComponentFamily dynamics t Index)
    (indices : List Index) :
    List (Definition57LinearOperator
      (Definition51FullConfiguration d N)) :=
  indices.map components.operator

@[simp]
theorem operators_nil
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51PartialFlowComponentFamily dynamics t Index) :
    components.operators [] = [] :=
  rfl

@[simp]
theorem operators_cons
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51PartialFlowComponentFamily dynamics t Index)
    (index : Index) (indices : List Index) :
    components.operators (index :: indices) =
      components.operator index :: components.operators indices :=
  rfl

@[simp]
theorem operators_append
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51PartialFlowComponentFamily dynamics t Index)
    (first second : List Index) :
    components.operators (first ++ second) =
      components.operators first ++ components.operators second := by
  exact List.map_append

end Definition51PartialFlowComponentFamily

/-! ## Explicit two-order interchange data -/

/-- The analytic witnesses needed to commute the flow operators belonging
to one ordered pair of components.  Both composition directions are named:
neither is inferred from the other or from coordinate disjointness. -/
structure Definition51PartialFlowTwoOrderWitness
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0) (first second : Definition51ParticleSubset N) : Prop where
  firstSecondSummable : Definition55FlowUniversallySummable
    ((definition51ExtendedPartialFlowMap dynamics first t) ∘
      definition51ExtendedPartialFlowMap dynamics second t)
  secondFirstSummable : Definition55FlowUniversallySummable
    ((definition51ExtendedPartialFlowMap dynamics second t) ∘
      definition51ExtendedPartialFlowMap dynamics first t)
  firstSecondFubini : Definition55FlowCompositionUniversallyFubini
    (definition51ExtendedPartialFlowMap dynamics first t)
    (definition51ExtendedPartialFlowMap dynamics second t)
  secondFirstFubini : Definition55FlowCompositionUniversallyFubini
    (definition51ExtendedPartialFlowMap dynamics second t)
    (definition51ExtendedPartialFlowMap dynamics first t)

/-- Disjoint support and the explicit two-order analytic witnesses imply
commutation of the two component flow operators. -/
theorem definition51PartialFlowComponentOperators_commute
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0) {Index : Type*}
    (components :
      Definition51PartialFlowComponentFamily dynamics t Index)
    (first second : Index)
    (hdisjoint :
      Disjoint (components.support first) (components.support second))
    (witness : Definition51PartialFlowTwoOrderWitness dynamics t
      (components.support first) (components.support second)) :
    Definition57OperatorsCommute
      (components.operator first) (components.operator second) :=
  definition51ExtendedPartialFlowLinearOperators_commute_of_disjoint
    dynamics (components.support first) (components.support second)
    hdisjoint t
    (components.universallySummable first)
    (components.universallySummable second)
    witness.firstSecondSummable witness.secondFirstSummable
    witness.firstSecondFubini witness.secondFirstFubini

/-! ## Common-carrier ordered regrouping -/

/-- Generic physical-support form of equation (5.28).

`full`, `retained`, and `discarded` are lists of component indices, and
`partition` is the explicit order-changing permutation.  The right-hand
side is intentionally parenthesized as

`retained ∘ (middle ∘ discarded)`.

The theorem derives, rather than assumes, both commutation inputs of
`definition57Equation528_ordered_regrouping`.  It does not identify these
generic components with molecule components. -/
theorem definition510Equation528_partialDynamics_regrouping
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0) {Index : Type*}
    (components :
      Definition51PartialFlowComponentFamily dynamics t Index)
    (full retained discarded : List Index)
    (partition : full.Perm (retained ++ discarded))
    (pairwiseDisjoint : ∀ first ∈ full, ∀ second ∈ full,
      first ≠ second →
        Disjoint (components.support first) (components.support second))
    (twoOrderWitness : ∀ first ∈ full, ∀ second ∈ full,
      first ≠ second →
        Definition51PartialFlowTwoOrderWitness dynamics t
          (components.support first) (components.support second))
    (retainedSupport : Definition51ParticleSubset N)
    (middleMultiplier : Definition51FullConfiguration d N → ℝ)
    (middleDependsOnRetained :
      Definition51FunctionDependsOnlyOn retainedSupport middleMultiplier)
    (discardedDisjointRetained : ∀ index ∈ discarded,
      Disjoint retainedSupport (components.support index)) :
    (definition57ComposeOperators (components.operators full)).comp
        (definition57MultiplicationOperator middleMultiplier) =
      (definition57ComposeOperators
          (components.operators retained)).comp
        ((definition57MultiplicationOperator middleMultiplier).comp
          (definition57ComposeOperators
            (components.operators discarded))) := by
  apply definition57Equation528_ordered_regrouping
      (components.operators full)
      (components.operators retained)
      (components.operators discarded)
      (definition57MultiplicationOperator middleMultiplier)
  · simpa only [Definition51PartialFlowComponentFamily.operators,
      List.map_append] using partition.map components.operator
  · intro firstOperator hfirst secondOperator hsecond
    rcases List.mem_map.mp hfirst with
      ⟨first, hfirstFull, rfl⟩
    rcases List.mem_map.mp hsecond with
      ⟨second, hsecondFull, rfl⟩
    by_cases heq : first = second
    · subst second
      rfl
    · exact definition51PartialFlowComponentOperators_commute
        dynamics t components first second
        (pairwiseDisjoint first hfirstFull second hsecondFull heq)
        (twoOrderWitness first hfirstFull second hsecondFull heq)
  · intro operator hoperator
    rcases List.mem_map.mp hoperator with ⟨index, hindex, rfl⟩
    exact
      definition51ExtendedPartialFlowLinearOperator_commutesWithMultiplication_of_disjoint
        dynamics retainedSupport (components.support index)
        (discardedDisjointRetained index hindex) t
        (components.universallySummable index)
        middleMultiplier middleDependsOnRetained

/-- Pointwise form of the common-carrier regrouping.  It makes the
right-to-left action order explicit: discarded flow first, then the middle
multiplier, then the retained flow block. -/
theorem definition510Equation528_partialDynamics_regrouping_apply
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0) {Index : Type*}
    (components :
      Definition51PartialFlowComponentFamily dynamics t Index)
    (full retained discarded : List Index)
    (partition : full.Perm (retained ++ discarded))
    (pairwiseDisjoint : ∀ first ∈ full, ∀ second ∈ full,
      first ≠ second →
        Disjoint (components.support first) (components.support second))
    (twoOrderWitness : ∀ first ∈ full, ∀ second ∈ full,
      first ≠ second →
        Definition51PartialFlowTwoOrderWitness dynamics t
          (components.support first) (components.support second))
    (retainedSupport : Definition51ParticleSubset N)
    (middleMultiplier : Definition51FullConfiguration d N → ℝ)
    (middleDependsOnRetained :
      Definition51FunctionDependsOnlyOn retainedSupport middleMultiplier)
    (discardedDisjointRetained : ∀ index ∈ discarded,
      Disjoint retainedSupport (components.support index))
    (f : Definition57Function (Definition51FullConfiguration d N)) :
    definition57ComposeOperators (components.operators full)
        (definition57MultiplicationOperator middleMultiplier f) =
      definition57ComposeOperators (components.operators retained)
        (definition57MultiplicationOperator middleMultiplier
          (definition57ComposeOperators
            (components.operators discarded) f)) := by
  have hregroup := definition510Equation528_partialDynamics_regrouping
    dynamics t components full retained discarded partition
    pairwiseDisjoint twoOrderWitness retainedSupport middleMultiplier
    middleDependsOnRetained discardedDisjointRetained
  exact congrArg
    (fun operator : Definition57LinearOperator
      (Definition51FullConfiguration d N) => operator f) hregroup

end

end Boltzmann.HardSphere
