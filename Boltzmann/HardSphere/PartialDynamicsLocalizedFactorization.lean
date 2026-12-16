module

public import Boltzmann.HardSphere.PartialDynamicsLocalizedOperators

/-!
# Factorization of localized partial-dynamics blocks

The partial-flow surrogate for the retained block in equation (5.28) is a
composition of localized factors `S_j o 1_j`.  To compare its multipliers
with equation (5.10), one moves every local multiplier to the right of the
retained partial-flow block without changing the order of the flows.  This
file proves that algebraic step on the common ambient carrier.  It does not
identify the Definition-5.1 partial flows with molecule-prescribed flows.

The proof uses only pairwise disjoint particle supports.  Disjointness makes
the multiplier belonging to one component invariant under every other
component flow.  No commutation of the flow operators themselves, and hence
no two-order Fubini witness, is needed for this factorization.  The input list
is required to be duplicate-free so that a component multiplier is never
moved through its own flow.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

namespace Definition51LocalizedPartialFlowComponentFamily

/-- The ordered list of bare partial-flow operators associated with a list
of localized components. -/
def flowOperators
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (indices : List Index) :
    List (Definition57LinearOperator
      (Definition51FullConfiguration d N)) :=
  indices.map components.flowOperator

@[simp]
theorem flowOperators_nil
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index) :
    components.flowOperators [] = [] :=
  rfl

@[simp]
theorem flowOperators_cons
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (first : Index) (rest : List Index) :
    components.flowOperators (first :: rest) =
      components.flowOperator first :: components.flowOperators rest :=
  rfl

@[simp]
theorem flowOperators_append
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (first second : List Index) :
    components.flowOperators (first ++ second) =
      components.flowOperators first ++ components.flowOperators second := by
  exact List.map_append

/-- Pointwise product of all local component multipliers in the displayed
list order.  The codomain is commutative, but retaining the list definition
makes the relation with the ordered operator block explicit. -/
def multiplierProduct
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (indices : List Index) :
    Definition51FullConfiguration d N → ℝ :=
  fun z0 ↦ (indices.map fun index ↦
    components.localMultiplier index z0).prod

@[simp]
theorem multiplierProduct_nil
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (z0 : Definition51FullConfiguration d N) :
    components.multiplierProduct [] z0 = 1 :=
  rfl

@[simp]
theorem multiplierProduct_cons
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {dynamics : Definition51PartialDynamicsRealization d N epsilon rule}
    {t : ℝ≥0} {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (first : Index) (rest : List Index)
    (z0 : Definition51FullConfiguration d N) :
    components.multiplierProduct (first :: rest) z0 =
      components.localMultiplier first z0 *
        components.multiplierProduct rest z0 :=
  rfl

end Definition51LocalizedPartialFlowComponentFamily

/-! ## Separation of local flows and local multipliers -/

/-- A duplicate-free block of localized factors on pairwise disjoint supports
splits into the ordered bare-flow block followed by multiplication by the
product of all local multipliers:

`(S_1 o 1_1) o ... o (S_k o 1_k)
    = (S_1 o ... o S_k) o (1_1 ... 1_k)`.

The flow order is unchanged.  The proof never commutes two flow operators. -/
theorem definition51LocalizedPartialFlowComponentOperators_factorization
    {d N : ℕ} {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0) {Index : Type*}
    (components :
      Definition51LocalizedPartialFlowComponentFamily dynamics t Index)
    (indices : List Index)
    (indicesNodup : indices.Nodup)
    (pairwiseDisjoint : ∀ first ∈ indices, ∀ second ∈ indices,
      first ≠ second →
        Disjoint (components.support first) (components.support second)) :
    definition57ComposeOperators (components.operators indices) =
      (definition57ComposeOperators
          (components.flowOperators indices)).comp
        (definition57MultiplicationOperator
          (components.multiplierProduct indices)) := by
  induction indices with
  | nil =>
      apply LinearMap.ext
      intro f
      funext z0
      change f z0 = 1 * f z0
      ring
  | cons first rest ih =>
      have hfirstNotMem : first ∉ rest :=
        (List.nodup_cons.mp indicesNodup).1
      have hrestNodup : rest.Nodup :=
        (List.nodup_cons.mp indicesNodup).2
      have hrestDisjoint : ∀ left ∈ rest, ∀ right ∈ rest,
          left ≠ right →
            Disjoint (components.support left) (components.support right) := by
        intro left hleft right hright hne
        exact pairwiseDisjoint left (by simp [hleft]) right
          (by simp [hright]) hne
      have hrestFactor := ih hrestNodup hrestDisjoint
      have hflowBlockCommutes : Definition57OperatorsCommute
          (definition57ComposeOperators (components.flowOperators rest))
          (components.multiplierOperator first) := by
        apply definition57ComposeOperators_commutes_with
        intro operator hoperator
        rcases List.mem_map.mp hoperator with
          ⟨second, hsecond, rfl⟩
        have hne : first ≠ second := by
          intro heq
          subst second
          exact hfirstNotMem hsecond
        exact
          definition51ExtendedPartialFlowLinearOperator_commutesWithMultiplication_of_disjoint
            dynamics (components.support first)
            (components.support second)
            (pairwiseDisjoint first (by simp) second
              (by simp [hsecond]) hne)
            t (components.universallySummable second)
            (components.localMultiplier first)
            (components.localMultiplierDepends first)
      apply LinearMap.ext
      intro f
      change components.flowOperator first
          (components.multiplierOperator first
            (definition57ComposeOperators (components.operators rest) f)) =
        components.flowOperator first
          (definition57ComposeOperators (components.flowOperators rest)
            (definition57MultiplicationOperator
              (components.multiplierProduct (first :: rest)) f))
      rw [hrestFactor]
      apply congrArg (components.flowOperator first)
      change components.multiplierOperator first
          (definition57ComposeOperators (components.flowOperators rest)
            (definition57MultiplicationOperator
              (components.multiplierProduct rest) f)) =
        definition57ComposeOperators (components.flowOperators rest)
          (definition57MultiplicationOperator
            (components.multiplierProduct (first :: rest)) f)
      have hswap := congrArg
        (fun operator : Definition57LinearOperator
            (Definition51FullConfiguration d N) ↦
          operator
            (definition57MultiplicationOperator
              (components.multiplierProduct rest) f))
        hflowBlockCommutes
      change definition57ComposeOperators (components.flowOperators rest)
          (components.multiplierOperator first
            (definition57MultiplicationOperator
              (components.multiplierProduct rest) f)) =
        components.multiplierOperator first
          (definition57ComposeOperators (components.flowOperators rest)
            (definition57MultiplicationOperator
              (components.multiplierProduct rest) f)) at hswap
      rw [← hswap]
      apply congrArg
        (definition57ComposeOperators (components.flowOperators rest))
      funext z0
      change components.localMultiplier first z0 *
          (components.multiplierProduct rest z0 * f z0) =
        components.multiplierProduct (first :: rest) z0 * f z0
      rw [Definition51LocalizedPartialFlowComponentFamily.multiplierProduct_cons]
      ring

end

end Boltzmann.HardSphere
