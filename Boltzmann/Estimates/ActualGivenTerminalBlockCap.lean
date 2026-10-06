module

public import Boltzmann.Estimates.ActualRefinedComponentBound
public import Boltzmann.Estimates.ActualLayerPrefixPreservation

/-!
# Component cap for the GIVEN completed actual layer block

Definition 12.8 and Proposition 12.9, complete proof Parts 1--3,
printed137--139 of the locked arXiv:2408.07818v3 paper.
The existing finite-layer constructor already fixes its blocks. Apply
terminal positive-cluster separation and the original cluster cap to
THAT block, then the actual component rank-sum identity to its own target.
Do not call another existential one-layer constructor.

The retained terminal premise is the literal field proved in
IsCompletedOriginalLayerRefinement, not a new external hypothesis.
The original cluster cap and forest remain explicit inputs; their
transport from the initial molecule through earlier blocks is separate.
No global thin-index or whole Proposition12.9 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open scoped BigOperators
noncomputable section

private theorem c2650_clusterSum_le
    {data target : MoleculeData} (wf : data.WellFormed)
    (trace : ODeletionPrefix data target)
    (layer : AtomLayer data.layers.bounds)
    (refines : trace.IsExactLayerRefining layer)
    (Gamma : ℤ) (gammaNonnegative : 0 ≤ Gamma)
    (originalCap : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber wf layer cluster ≤ Gamma)
    (terminal : ∀ p q : data.ExactLayerLine layer,
      0 < data.exactLayerClusterRecollisionNumber wf layer
        (data.exactLayerClusterOfLine layer p) →
      0 < data.exactLayerClusterRecollisionNumber wf layer
        (data.exactLayerClusterOfLine layer q) →
      target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
        (trace.exactLayerLineEquiv layer p) (trace.exactLayerLineEquiv layer q) →
      data.exactLayerClusterOfLine layer p = data.exactLayerClusterOfLine layer q) :
    ∀ component : target.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer),
      (∑ cluster ∈ target.exactLayerClustersInComponent
          (AtomLayer.cast trace.bounds_eq layer) component,
        target.exactLayerClusterRecollisionNumber trace.target_wellFormed
          (AtomLayer.cast trace.bounds_eq layer) cluster) ≤ Gamma := by
  classical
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
end Boltzmann.Molecule

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
noncomputable section

/-- Apply the original component cap to the SAME given actual terminal block.
No new target, trace or successful execution is chosen. Original forests
and cluster caps are the only structural quantitative inputs; terminal
separation is the literal conclusion retained by the finite constructor. -/
theorem actualGivenTerminalBlock_componentRecollision_le
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer M.data.layers.bounds)
    (refines : trace.IsExactLayerRefining layer)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (Gamma : ℤ) (gammaNonnegative : 0 ≤ Gamma)
    (originalCap : ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤ Gamma)
    (terminal : ∀ p q : M.data.ExactLayerLine layer,
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed layer
        (M.data.exactLayerClusterOfLine layer p) →
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed layer
        (M.data.exactLayerClusterOfLine layer q) →
      N.data.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
        (trace.exactLayerLineEquiv layer p) (trace.exactLayerLineEquiv layer q) →
      M.data.exactLayerClusterOfLine layer p = M.data.exactLayerClusterOfLine layer q) :
    ∀ component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.MoleculeComponent,
      (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentRecollisionNumber
        (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation
        component ≤ Gamma := by
  classical
  have targetForest := trace.exactLayerClusterGraphIsForest_target layer forest
  have clusterBound := c2650_clusterSum_le M.wellFormed trace layer refines
    Gamma gammaNonnegative originalCap terminal
  intro component
  obtain ⟨original, rfl⟩ :=
    (layerCutDefinition57ComponentEquiv N (AtomLayer.cast trace.bounds_eq layer)).surjective
      component
  rw [layerCut_componentRecollisionNumber_eq_originalClusterSum_of_forest N
    (AtomLayer.cast trace.bounds_eq layer) targetForest original]
  exact clusterBound original

end
end Boltzmann.HardSphere
