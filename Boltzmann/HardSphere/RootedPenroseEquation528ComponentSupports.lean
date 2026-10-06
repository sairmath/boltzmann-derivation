module

public import Boltzmann.HardSphere.PartialDynamicsLocalizedOperators
public import Boltzmann.HardSphere.RootedPenroseMolecule

/-!
# Rooted component supports for equation (5.28)

For a selected rooted Penrose forest `F`, the retained base clusters are the
union of the connected components of `Cl_F` containing an external root.
The discarded base clusters are its complement.  An exact indexed component
family identifies the one-based component labels with those base clusters.
This file transports the retained/discarded partition through that
equivalence and associates each transported label with the particle support
supplied by the indexed family.

`Definition55ComponentRealizationPredicate` is intentionally abstract in
the upstream component-family interface.  Consequently, the cluster-label
transport proved here is unconditional, while interpreting the chosen
component molecule and its particle set as the physical realization of the
corresponding base cluster remains conditional on a later concrete
instantiation of that predicate.

The final theorem applies the generic common-carrier regrouping theorem to
these exact support lists.  Universal summability and both Fubini orders for
every distinct component pair remain explicit hypotheses.  No physical
summability is claimed.  The theorem also does not identify these partial
flow operators or the middle multiplier with the molecule operators and
interaction/order indicators appearing in equations (5.10) and (5.28); that
is the remaining
molecule-operator bridge.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

/-! ## Retained and discarded base clusters -/

/-- The exact retained base-cluster set: the union of the `Cl_F` components
containing at least one external root cluster. -/
def definition510RetainedRootedBaseClusterSet
    {N ell s Lambda : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    Finset (Definition510BaseCluster base) :=
  (definition510RootedTruncatedPenroseData base s_le_N)
    |>.rootedComponentUnion F.1

/-- The exact discarded base-cluster set.  This is the complement appearing
in the definition of the discarded C-molecule `M'`. -/
def definition510DiscardedRootedBaseClusterSet
    {N ell s Lambda : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    Finset (Definition510BaseCluster base) :=
  (definition510RootedTruncatedPenroseData base s_le_N)
    |>.discardedClusters F.1

@[simp]
theorem definition510_memRetainedRootedBaseClusterSet_iff
    {N ell s Lambda : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (cluster : Definition510BaseCluster base) :
    cluster ∈ definition510RetainedRootedBaseClusterSet base s_le_N F ↔
      cluster ∈ ((definition510RootedTruncatedPenroseData base s_le_N)
        |>.rootedComponentUnion F.1) :=
  Iff.rfl

@[simp]
theorem definition510_memDiscardedRootedBaseClusterSet_iff
    {N ell s Lambda : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (cluster : Definition510BaseCluster base) :
    cluster ∈ definition510DiscardedRootedBaseClusterSet base s_le_N F ↔
      cluster ∉ definition510RetainedRootedBaseClusterSet base s_le_N F := by
  exact (definition510RootedTruncatedPenroseData base s_le_N)
    |>.mem_discardedClusters_iff F.1 cluster

theorem definition510RetainedDiscardedRootedBaseClusterSet_disjoint
    {N ell s Lambda : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    Disjoint
      (definition510RetainedRootedBaseClusterSet base s_le_N F)
      (definition510DiscardedRootedBaseClusterSet base s_le_N F) := by
  classical
  rw [Finset.disjoint_left]
  intro cluster hretained hdiscarded
  exact (definition510_memDiscardedRootedBaseClusterSet_iff
    base s_le_N F cluster).mp hdiscarded hretained

theorem definition510RetainedDiscardedRootedBaseClusterSet_union
    {N ell s Lambda : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    definition510RetainedRootedBaseClusterSet base s_le_N F ∪
        definition510DiscardedRootedBaseClusterSet base s_le_N F =
      Finset.univ := by
  classical
  ext cluster
  by_cases hretained :
      cluster ∈ definition510RetainedRootedBaseClusterSet base s_le_N F
  · simp [hretained]
  · have hdiscarded :
        cluster ∈ definition510DiscardedRootedBaseClusterSet
          base s_le_N F :=
      (definition510_memDiscardedRootedBaseClusterSet_iff
        base s_le_N F cluster).mpr hretained
    simp [hdiscarded]

/-! ## Exact transport to one-based component labels -/

/-- The preimage of the retained rooted base clusters under the exact
component enumeration. -/
def definition510RetainedComponentLabelSet
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    Finset (Definition55ComponentLabel k) := by
  classical
  exact Finset.univ.filter fun index ↦
    components.componentEquiv index ∈
      definition510RetainedRootedBaseClusterSet base s_le_N F

/-- The preimage of the discarded rooted base clusters under the exact
component enumeration. -/
def definition510DiscardedComponentLabelSet
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    Finset (Definition55ComponentLabel k) := by
  classical
  exact Finset.univ.filter fun index ↦
    components.componentEquiv index ∈
      definition510DiscardedRootedBaseClusterSet base s_le_N F

@[simp]
theorem definition510_memRetainedComponentLabelSet_iff
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (index : Definition55ComponentLabel k) :
    index ∈ definition510RetainedComponentLabelSet
        base s_le_N components F ↔
      components.componentEquiv index ∈
        definition510RetainedRootedBaseClusterSet base s_le_N F := by
  classical
  simp [definition510RetainedComponentLabelSet]

@[simp]
theorem definition510_memDiscardedComponentLabelSet_iff
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (index : Definition55ComponentLabel k) :
    index ∈ definition510DiscardedComponentLabelSet
        base s_le_N components F ↔
      components.componentEquiv index ∈
        definition510DiscardedRootedBaseClusterSet base s_le_N F := by
  classical
  simp [definition510DiscardedComponentLabelSet]

/-- Mapping the retained component labels forward recovers exactly the
retained rooted base-cluster set. -/
theorem definition510RetainedComponentLabelSet_image_componentEquiv
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    (definition510RetainedComponentLabelSet base s_le_N components F).image
        components.componentEquiv =
      definition510RetainedRootedBaseClusterSet base s_le_N F := by
  classical
  ext cluster
  constructor
  · intro hcluster
    rcases Finset.mem_image.mp hcluster with
      ⟨index, hindex, rfl⟩
    exact (definition510_memRetainedComponentLabelSet_iff
      base s_le_N components F index).mp hindex
  · intro hcluster
    refine Finset.mem_image.mpr
      ⟨components.componentEquiv.symm cluster, ?_, ?_⟩
    · exact (definition510_memRetainedComponentLabelSet_iff
        base s_le_N components F _).mpr (by simpa)
    · exact components.componentEquiv.apply_symm_apply cluster

/-- Mapping the discarded component labels forward recovers exactly the
discarded rooted base-cluster set. -/
theorem definition510DiscardedComponentLabelSet_image_componentEquiv
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    (definition510DiscardedComponentLabelSet base s_le_N components F).image
        components.componentEquiv =
      definition510DiscardedRootedBaseClusterSet base s_le_N F := by
  classical
  ext cluster
  constructor
  · intro hcluster
    rcases Finset.mem_image.mp hcluster with
      ⟨index, hindex, rfl⟩
    exact (definition510_memDiscardedComponentLabelSet_iff
      base s_le_N components F index).mp hindex
  · intro hcluster
    refine Finset.mem_image.mpr
      ⟨components.componentEquiv.symm cluster, ?_, ?_⟩
    · apply (definition510_memDiscardedComponentLabelSet_iff
        base s_le_N components F _).mpr
      rw [components.componentEquiv.apply_symm_apply]
      exact hcluster
    · exact components.componentEquiv.apply_symm_apply cluster

theorem definition510RetainedDiscardedComponentLabelSet_disjoint
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    Disjoint
      (definition510RetainedComponentLabelSet base s_le_N components F)
      (definition510DiscardedComponentLabelSet
        base s_le_N components F) := by
  classical
  rw [Finset.disjoint_left]
  intro index hretained hdiscarded
  have hretainedCluster :=
    (definition510_memRetainedComponentLabelSet_iff
      base s_le_N components F index).mp hretained
  have hdiscardedCluster :=
    (definition510_memDiscardedComponentLabelSet_iff
      base s_le_N components F index).mp hdiscarded
  exact (Finset.disjoint_left.mp
    (definition510RetainedDiscardedRootedBaseClusterSet_disjoint
      base s_le_N F)) hretainedCluster hdiscardedCluster

theorem definition510RetainedDiscardedComponentLabelSet_union
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    definition510RetainedComponentLabelSet base s_le_N components F ∪
        definition510DiscardedComponentLabelSet
          base s_le_N components F =
      Finset.univ := by
  classical
  ext index
  by_cases hretained : index ∈
      definition510RetainedComponentLabelSet base s_le_N components F
  · simp [hretained]
  · have hclusterNotRetained :
        components.componentEquiv index ∉
          definition510RetainedRootedBaseClusterSet base s_le_N F := by
      simpa only [definition510_memRetainedComponentLabelSet_iff] using
        hretained
    have hclusterDiscarded :
        components.componentEquiv index ∈
          definition510DiscardedRootedBaseClusterSet base s_le_N F :=
      (definition510_memDiscardedRootedBaseClusterSet_iff
        base s_le_N F _).mpr hclusterNotRetained
    have hdiscarded : index ∈
        definition510DiscardedComponentLabelSet
          base s_le_N components F :=
      (definition510_memDiscardedComponentLabelSet_iff
        base s_le_N components F index).mpr hclusterDiscarded
    simp [hdiscarded]

/-! ## Exact finite lists and their partition -/

/-- An explicit finite list containing every one-based component label
exactly once. -/
def definition510FullComponentLabelList (k : ℕ) :
    List (Definition55ComponentLabel k) :=
  (Finset.univ : Finset (Definition55ComponentLabel k)).toList

/-- The retained component-label list. -/
def definition510RetainedComponentLabelList
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    List (Definition55ComponentLabel k) :=
  (definition510RetainedComponentLabelSet
    base s_le_N components F).toList

/-- The discarded component-label list. -/
def definition510DiscardedComponentLabelList
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    List (Definition55ComponentLabel k) :=
  (definition510DiscardedComponentLabelSet
    base s_le_N components F).toList

/-- The full component-label list is a permutation of the retained list
followed by the discarded list. -/
theorem definition510FullComponentLabelList_perm_retained_append_discarded
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    (definition510FullComponentLabelList k).Perm
      (definition510RetainedComponentLabelList
          base s_le_N components F ++
        definition510DiscardedComponentLabelList
          base s_le_N components F) := by
  classical
  have hrightNodup :
      (definition510RetainedComponentLabelList
          base s_le_N components F ++
        definition510DiscardedComponentLabelList
          base s_le_N components F).Nodup := by
    rw [List.nodup_append']
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    rw [List.disjoint_left]
    intro index hretained hdiscarded
    exact (Finset.disjoint_left.mp
      (definition510RetainedDiscardedComponentLabelSet_disjoint
        base s_le_N components F))
        (Finset.mem_toList.mp hretained)
        (Finset.mem_toList.mp hdiscarded)
  apply (List.perm_ext_iff_of_nodup
    (Finset.nodup_toList _) hrightNodup).mpr
  intro index
  simp only [definition510RetainedComponentLabelList,
    definition510DiscardedComponentLabelList,
    Finset.mem_toList, Finset.mem_univ, List.mem_append, true_iff]
  have hunion : index ∈
      definition510RetainedComponentLabelSet
          base s_le_N components F ∪
        definition510DiscardedComponentLabelSet
          base s_le_N components F := by
    rw [definition510RetainedDiscardedComponentLabelSet_union
      base s_le_N components F]
    exact Finset.mem_univ index
  exact Finset.mem_union.mp hunion

/-! ## Particle support of the retained component block -/

/-- The particle support assigned to the retained component block by the
indexed family: the union of the particle sets of precisely the retained
component labels.  Its identification with the physical particle support of
the base clusters depends on the concrete component-realization predicate. -/
def definition510RetainedComponentParticleSupport
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda) :
    Definition51ParticleSubset N :=
  (definition510RetainedComponentLabelSet
    base s_le_N components F).biUnion fun index ↦
      (components.component index).particleSet

/-- Every discarded component particle set is disjoint from the exact union
of retained component particle sets. -/
theorem definition510RetainedComponentParticleSupport_disjoint_discarded
    {N ell k s Lambda : ℕ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (discardedIndex : Definition55ComponentLabel k)
    (hdiscarded : discardedIndex ∈
      definition510DiscardedComponentLabelSet
        base s_le_N components F) :
    Disjoint
      (definition510RetainedComponentParticleSupport
        base s_le_N components F)
      (components.component discardedIndex).particleSet := by
  classical
  rw [Finset.disjoint_left]
  intro particle hretainedParticle hdiscardedParticle
  rw [definition510RetainedComponentParticleSupport,
    Finset.mem_biUnion] at hretainedParticle
  rcases hretainedParticle with
    ⟨retainedIndex, hretainedIndex, hparticle⟩
  have hne : retainedIndex ≠ discardedIndex := by
    intro heq
    subst retainedIndex
    exact (Finset.disjoint_left.mp
      (definition510RetainedDiscardedComponentLabelSet_disjoint
        base s_le_N components F)) hretainedIndex hdiscarded
  exact (Finset.disjoint_left.mp
    (components.particleSets_disjoint retainedIndex discardedIndex hne))
      hparticle hdiscardedParticle

/-! ## Conditional localized regrouping on the exact support lists -/

/-- Equip an exact indexed molecule-component family with the analytic and
local-multiplier data of the generic localized partial-flow abstraction.

The local multipliers and their coordinate-dependence proofs are supplied;
this constructor does not identify them with the literal Definition-5.3
truncated indicators. -/
def definition510IndexedComponentLocalizedPartialFlowFamily
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (base : Definition55FullOneLayerCMolecule N ell)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0)
    (summable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition51ExtendedPartialFlowMap dynamics
          (components.component index).particleSet t))
    (localMultiplier : Definition55ComponentLabel k →
      Definition51FullConfiguration d N → ℝ)
    (localMultiplierDepends : ∀ index : Definition55ComponentLabel k,
      Definition51FunctionDependsOnlyOn
        (components.component index).particleSet
        (localMultiplier index)) :
    Definition51LocalizedPartialFlowComponentFamily dynamics t
      (Definition55ComponentLabel k) where
  support index := (components.component index).particleSet
  universallySummable := summable
  localMultiplier := localMultiplier
  localMultiplierDepends := localMultiplierDepends

@[simp]
theorem definition510IndexedComponentLocalizedPartialFlowFamily_support
    {d N ell k : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (base : Definition55FullOneLayerCMolecule N ell)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0)
    (summable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition51ExtendedPartialFlowMap dynamics
          (components.component index).particleSet t))
    (localMultiplier : Definition55ComponentLabel k →
      Definition51FullConfiguration d N → ℝ)
    (localMultiplierDepends : ∀ index : Definition55ComponentLabel k,
      Definition51FunctionDependsOnlyOn
        (components.component index).particleSet
        (localMultiplier index))
    (index : Definition55ComponentLabel k) :
    (definition510IndexedComponentLocalizedPartialFlowFamily
      base components dynamics t summable localMultiplier
        localMultiplierDepends).support index =
      (components.component index).particleSet :=
  rfl

/-- Localized equation-(5.28) regrouping for the exact rooted
retained/discarded component support lists.

Every list entry is the generic factor `S_j ∘ 1_j`.  Universal
summability, both pairwise Fubini orders, every local multiplier, and all
coordinate-dependence proofs are explicit inputs.  The theorem makes no
claim that these inputs are the physical Definition-5.3 and
equation-(5.10) realizations. -/
theorem definition510Equation528_rootedComponentSupports_regrouping
    {d N ell k s Lambda : ℕ} {epsilon : ℝ}
    {IsComponent : Definition55ComponentRealizationPredicate N ell}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (components : Definition55IndexedComponentFamily (k := k)
      IsComponent base)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (dynamics : Definition51PartialDynamicsRealization d N epsilon rule)
    (t : ℝ≥0)
    (summable : ∀ index : Definition55ComponentLabel k,
      Definition55FlowUniversallySummable
        (definition51ExtendedPartialFlowMap dynamics
          (components.component index).particleSet t))
    (localMultiplier : Definition55ComponentLabel k →
      Definition51FullConfiguration d N → ℝ)
    (localMultiplierDepends : ∀ index : Definition55ComponentLabel k,
      Definition51FunctionDependsOnlyOn
        (components.component index).particleSet
        (localMultiplier index))
    (twoOrderWitness :
      ∀ first second : Definition55ComponentLabel k,
        first ≠ second →
          Definition51PartialFlowTwoOrderWitness dynamics t
            (components.component first).particleSet
            (components.component second).particleSet)
    (middleMultiplier : Definition51FullConfiguration d N → ℝ)
    (middleDependsOnRetained : Definition51FunctionDependsOnlyOn
      (definition510RetainedComponentParticleSupport
        base s_le_N components F) middleMultiplier) :
    let localizedComponents :=
      definition510IndexedComponentLocalizedPartialFlowFamily
        base components dynamics t summable localMultiplier
          localMultiplierDepends
    (definition57ComposeOperators
        (localizedComponents.operators
          (definition510FullComponentLabelList k))).comp
        (definition57MultiplicationOperator middleMultiplier) =
      (definition57ComposeOperators
          (localizedComponents.operators
            (definition510RetainedComponentLabelList
              base s_le_N components F))).comp
        ((definition57MultiplicationOperator middleMultiplier).comp
          (definition57ComposeOperators
            (localizedComponents.operators
              (definition510DiscardedComponentLabelList
                base s_le_N components F)))) := by
  dsimp only
  exact definition510Equation528_localizedPartialDynamics_regrouping
    dynamics t
    (definition510IndexedComponentLocalizedPartialFlowFamily
      base components dynamics t summable localMultiplier
        localMultiplierDepends)
    (definition510FullComponentLabelList k)
    (definition510RetainedComponentLabelList base s_le_N components F)
    (definition510DiscardedComponentLabelList base s_le_N components F)
    (definition510FullComponentLabelList_perm_retained_append_discarded
      base s_le_N components F)
    (fun first _ second _ hne ↦
      components.particleSets_disjoint first second hne)
    (fun first _ second _ hne ↦ twoOrderWitness first second hne)
    (definition510RetainedComponentParticleSupport
      base s_le_N components F)
    middleMultiplier middleDependsOnRetained
    (fun index hindex ↦
      definition510RetainedComponentParticleSupport_disjoint_discarded
        base s_le_N components F index (Finset.mem_toList.mp hindex))

end

end Boltzmann.HardSphere
