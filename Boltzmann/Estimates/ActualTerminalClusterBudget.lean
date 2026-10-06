module

public import Boltzmann.Estimates.ActualRefiningPrefixCount

/-!
# The actual terminal component's cluster-sum budget

Construct the SAME bounded actual refining prefix once. Its original-rank
terminal law implies that at most one positive target exact cluster can
belong to any one literal target complete-component owner fiber. Actual
termwise rank transport supplies that cluster's original cap; every other
summand is zero by nonnegativity. Empty-line and all-zero fibers remain.

This is a bound for the literal target CLUSTER SUM. Identifying that sum
with the actual component recollision number is a separate restriction
theorem, not an assumption or a conclusion of this file.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The SAME constructed actual prefix retains its original deletion
budget and terminal law, and each target component's literal exact-cluster
rank sum is bounded by the ORIGINAL cluster cap. The source cap is honest
input for a later P10.4 application; target uniqueness and rank transport
are derived, not new premises. This is not yet a component-rho theorem. -/
theorem exists_actualExactLayerRefiningPrefix_clusterSum_bounded
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (layer : AtomLayer data.layers.bounds)
    (forest : data.ExactLayerClusterGraphIsForest wf layer)
    (Gamma : ℤ) (gammaNonnegative : 0 ≤ Gamma)
    (originalCap : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber wf layer cluster ≤ Gamma) :
    ∃ target : MoleculeData, ∃ trace : ODeletionPrefix data target,
      trace.IsExactLayerRefining layer ∧ target.IsFull ∧
      target.ExactLayerClusterGraphIsForest trace.target_wellFormed
        (AtomLayer.cast trace.bounds_eq layer) ∧
      (trace.stepCount : ℤ) ≤ data.incidence.recollisionNumber
        wf.bondOrientation (data.layers.atomsAt layer) ∧
      (∀ p q : data.ExactLayerLine layer,
        0 < data.exactLayerClusterRecollisionNumber wf layer
          (data.exactLayerClusterOfLine layer p) →
        0 < data.exactLayerClusterRecollisionNumber wf layer
          (data.exactLayerClusterOfLine layer q) →
        target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
          (trace.exactLayerLineEquiv layer p)
          (trace.exactLayerLineEquiv layer q) →
        data.exactLayerClusterOfLine layer p =
          data.exactLayerClusterOfLine layer q) ∧
      ∀ component : target.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer),
        (∑ cluster ∈ target.exactLayerClustersInComponent
            (AtomLayer.cast trace.bounds_eq layer) component,
          target.exactLayerClusterRecollisionNumber trace.target_wellFormed
            (AtomLayer.cast trace.bounds_eq layer) cluster) ≤ Gamma := by
  classical
  obtain ⟨target, trace, refines, targetFull, targetForest, count, terminal⟩ :=
    data.exists_actualExactLayerRefiningPrefix_bounded wf full layer forest
  refine ⟨target, trace, refines, targetFull, targetForest, count, terminal, ?_⟩
  intro component
  let finalLayer := AtomLayer.cast trace.bounds_eq layer
  let fiber := target.exactLayerClustersInComponent finalLayer component
  let rank := target.exactLayerClusterRecollisionNumber trace.target_wellFormed finalLayer
  have targetCap (cluster : target.ExactLayerCluster finalLayer) : rank cluster ≤ Gamma := by
    obtain ⟨original, rfl⟩ := (trace.exactLayerClusterEquiv layer).surjective cluster
    change target.exactLayerClusterRecollisionNumber trace.target_wellFormed
      (AtomLayer.cast trace.bounds_eq layer) (trace.exactLayerClusterEquiv layer original) ≤ Gamma
    rw [trace.exactLayerClusterRecollisionNumber_map layer refines]
    exact originalCap original
  have uniquePositive (first second : target.ExactLayerCluster finalLayer)
      (firstMember : first ∈ fiber) (secondMember : second ∈ fiber)
      (firstPositive : 0 < rank first) (secondPositive : 0 < rank second) :
      first = second := by
    obtain ⟨sourceFirst, rfl⟩ := (trace.exactLayerClusterEquiv layer).surjective first
    obtain ⟨sourceSecond, rfl⟩ := (trace.exactLayerClusterEquiv layer).surjective second
    revert firstMember secondMember firstPositive secondPositive
    refine Quotient.inductionOn₂ sourceFirst sourceSecond ?_
    intro p q firstMember firstPositive secondMember secondPositive
    have firstRank := trace.exactLayerClusterRecollisionNumber_map layer refines
      (data.exactLayerClusterOfLine layer p)
    have secondRank := trace.exactLayerClusterRecollisionNumber_map layer refines
      (data.exactLayerClusterOfLine layer q)
    have originalFirstPositive : 0 < data.exactLayerClusterRecollisionNumber wf layer
        (data.exactLayerClusterOfLine layer p) := by
      rw [← firstRank]
      exact firstPositive
    have originalSecondPositive : 0 < data.exactLayerClusterRecollisionNumber wf layer
        (data.exactLayerClusterOfLine layer q) := by
      rw [← secondRank]
      exact secondPositive
    have firstOwner : target.exactLayerComponentOfLine finalLayer
        (trace.exactLayerLineEquiv layer p) = component := by
      have owner := (target.mem_exactLayerClustersInComponent finalLayer component
        (trace.exactLayerClusterEquiv layer (data.exactLayerClusterOfLine layer p))).mp firstMember
      simpa only [finalLayer, trace.exactLayerClusterEquiv_clusterOfLine,
        target.exactLayerClusterToComponent_clusterOfLine] using owner
    have secondOwner : target.exactLayerComponentOfLine finalLayer
        (trace.exactLayerLineEquiv layer q) = component := by
      have owner := (target.mem_exactLayerClustersInComponent finalLayer component
        (trace.exactLayerClusterEquiv layer (data.exactLayerClusterOfLine layer q))).mp secondMember
      simpa only [finalLayer, trace.exactLayerClusterEquiv_clusterOfLine,
        target.exactLayerClusterToComponent_clusterOfLine] using owner
    have connected := (target.exactLayerComponentOfLine_eq_iff finalLayer
      (trace.exactLayerLineEquiv layer p) (trace.exactLayerLineEquiv layer q)).mp
        (firstOwner.trans secondOwner.symm)
    exact congrArg (trace.exactLayerClusterEquiv layer)
      (terminal p q originalFirstPositive originalSecondPositive connected)
  change (∑ cluster ∈ fiber, rank cluster) ≤ Gamma
  by_cases positive : ∃ cluster ∈ fiber, 0 < rank cluster
  · obtain ⟨cluster, member, positive⟩ := positive
    have othersZero : ∀ other ∈ fiber, other ≠ cluster → rank other = 0 := by
      intro other otherMember different
      have nonnegative : 0 ≤ rank other :=
        target.exactLayerClusterRecollisionNumber_nonneg trace.target_wellFormed finalLayer other
      have notPositive : ¬ 0 < rank other := by
        intro otherPositive
        exact different (uniquePositive other cluster otherMember member otherPositive positive)
      omega
    rw [Finset.sum_eq_single_of_mem cluster member othersZero]
    exact targetCap cluster
  · have allZero : ∀ cluster ∈ fiber, rank cluster = 0 := by
      intro cluster member
      have nonnegative : 0 ≤ rank cluster :=
        target.exactLayerClusterRecollisionNumber_nonneg trace.target_wellFormed finalLayer cluster
      have notPositive : ¬ 0 < rank cluster := by
        intro clusterPositive
        exact positive ⟨cluster, member, clusterPositive⟩
      omega
    rw [Finset.sum_eq_zero allZero]
    exact gammaNonnegative

end

end Boltzmann.Molecule.MoleculeData
