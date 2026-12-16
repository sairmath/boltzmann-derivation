module

public import Boltzmann.HardSphere.RootedPenroseLinkedOwnerProduct

/-!
# Exact original base regions of actual retained Definition-5.14 slots

The supplied physical split link contains certified creation/restriction
geometry and a literal equality with its retained equation-(5.29) molecule.
A bare `Definition510Equation529RetainedBoundary` does not provide this
identification. The link's factor-locality field is inherited but unused;
no existence of such a link is claimed here.

The original base C-components belonging to one actual retained slot form
the INTERSECTION of the rooted component union with its graph-owner region.
The intersection matters for `none`: the owner convention also gives that
tag to discarded rootless components, which are not residual components.

The region is closed under ORIGINAL selected-forest connectivity. Its
literal retained-cluster reader uses the actual retained restriction and
creation trace, preserving the distinction between complete retained
components and original base C-components. Actual original AL-prime indices
are internal to this region exactly when their stored Definition-5.14 owner
is the displayed slot. No commuting deletion, new raw-edge equivalence,
physical factor equality, local boundary, or operator identity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

private theorem retainedOwnerRegion_clusterOwner_of_eq
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (small : (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N)
      |>.AllRootComponentsSmall parameters.Lambda split.source.2.1.1)
    (Hprev : Finset ℕ) (M : Definition57ExactFAtRoot parameters ell (Finset.Icc 1 s))
    (equal : M = split.retainedOwnerMolecule small)
    (cluster : Definition57ExactCluster M.1) :
    cast (congrArg (fun A => Option (Definition514SingleRoot A Hprev)) equal.symm)
      (split.actualGraphComponentOwner small Hprev
        (((definition510RootedTruncatedPenroseData
          (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).graphAt
          split.source.2.1.1).componentOf
            (split.trace.baseClusterEquivTargetDeletedCluster.symm
              (split.realization.retainedClusterEquivTargetRetainedCluster
                (cast (congrArg (fun A => Definition57ExactCluster A.1) equal)
                  cluster)).1))) =
      definition514ActualComponentOwner M Hprev
        (definition57ExactComponentOfCluster M.1 cluster) := by
  subst M
  simp only [cast_eq]
  apply (split.actualGraphComponentOwner_retainedCluster_eq_iff small Hprev cluster _).mpr
  exact (definition514ActualComponentOwner_eq_iff (split.retainedOwnerMolecule small)
    Hprev (definition57ExactComponentOfCluster (split.retainedOwnerMolecule small).1
      cluster) _).mp rfl

namespace Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

variable {N ell s d : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N} {epsilon : ℝ} {tau : PositiveLayerWidth}
  {split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  {regular : Definition57PhysicalExactIsFRepresentative parameters ell s
    split.realization.retainedWithExternalRoots}
  (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
    (d := d) split regular epsilon tau)

local notation "Base" => definition510Equation525PhysicalUnderlyingBase (Sigma.fst split.source)
local notation "Data" => definition510RootedTruncatedPenroseData Base s_le_N
local notation "Forest" => Sigma.fst (Sigma.snd split.source)
local notation "Retained" => link.realization.retainedExactFAtRoot

/-- The original base C-components of an ACTUAL retained slot. Discarded
rootless components are excluded even when their neutral owner is `none`. -/
def retainedOwnerBaseRegion (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot Retained Hprev)) :
    Finset (Definition510BaseCluster Base) := by
  classical
  exact (Data).rootedComponentUnion (Forest).1 ∩
    (Data).ownedComponentRegion (Forest).1 (link.graphComponentOwner Hprev) part

/-- Both retention and actual graph ownership are required. -/
theorem mem_retainedOwnerBaseRegion_iff (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot Retained Hprev))
    (cluster : Definition510BaseCluster Base) :
    cluster ∈ link.retainedOwnerBaseRegion Hprev part ↔
      cluster ∈ (Data).rootedComponentUnion (Forest).1 ∧
        link.graphComponentOwner Hprev (((Data).graphAt (Forest).1).componentOf cluster) =
          part := by
  classical
  simp only [retainedOwnerBaseRegion, Finset.mem_inter, (Data).mem_ownedComponentRegion_iff]

/-- The retained slot is a union of ORIGINAL selected-forest components. -/
theorem retainedOwnerBaseRegion_closed (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot Retained Hprev))
    {first second : Definition510BaseCluster Base}
    (member : first ∈ link.retainedOwnerBaseRegion Hprev part)
    (connected : (Data).SameComponentAt (Forest).1 first second) :
    second ∈ link.retainedOwnerBaseRegion Hprev part := by
  classical
  have firstMember := (link.mem_retainedOwnerBaseRegion_iff Hprev part first).mp member
  apply (link.mem_retainedOwnerBaseRegion_iff Hprev part second).mpr
  constructor
  · obtain ⟨root, rooted⟩ := ((Data).mem_rootedComponentUnion_iff (Forest).1 first).mp
      firstMember.1
    apply ((Data).mem_rootedComponentUnion_iff (Forest).1 second).mpr
    refine ⟨root, ((Data).mem_rootComponentVertices_iff (Forest).1 root second).mpr ?_⟩
    exact Relation.EqvGen.trans _ _ _
      (((Data).mem_rootComponentVertices_iff (Forest).1 root first).mp rooted) connected
  · have componentEqual := (((Data).graphAt (Forest).1).componentOf_eq_iff first second).mpr
      connected
    rw [← componentEqual]
    exact firstMember.2

/-- Decode the SAME retained deleted cluster through the proved molecule
equality, genuine retained restriction, and original creation trace. -/
def retainedClusterBaseReader (cluster : Definition57ExactCluster (Retained).1) :
    Definition510BaseCluster Base :=
  split.trace.baseClusterEquivTargetDeletedCluster.symm
    (split.realization.retainedClusterEquivTargetRetainedCluster
      (cast (congrArg (fun M => Definition57ExactCluster M.1)
        link.retainedOwnerMolecule_eq) cluster)).1

/-- Every decoded retained cluster lies in the original rooted union. -/
theorem retainedClusterBaseReader_mem_rootedComponentUnion
    (cluster : Definition57ExactCluster (Retained).1) :
    link.retainedClusterBaseReader cluster ∈ (Data).rootedComponentUnion (Forest).1 := by
  let mapped := cast (congrArg (fun M => Definition57ExactCluster M.1)
    link.retainedOwnerMolecule_eq) cluster
  exact (split.trace.mem_targetRetainedDeletedClusters_iff_base_mem_rootedComponentUnion
    s_le_N (split.realization.retainedClusterEquivTargetRetainedCluster mapped).1).mp
      (split.realization.retainedClusterEquivTargetRetainedCluster mapped).2

/-- Graph ownership of the literal base preimage is the ACTUAL complete
component ownership of the retained deleted cluster. -/
theorem graphComponentOwner_retainedClusterBaseReader (Hprev : Finset ℕ)
    (cluster : Definition57ExactCluster (Retained).1) :
    link.graphComponentOwner Hprev
        (((Data).graphAt (Forest).1).componentOf (link.retainedClusterBaseReader cluster)) =
      definition514ActualComponentOwner Retained Hprev
        (definition57ExactComponentOfCluster (Retained).1 cluster) := by
  unfold graphComponentOwner retainedClusterBaseReader
  exact retainedOwnerRegion_clusterOwner_of_eq split link.realization.regular Hprev
    Retained link.retainedOwnerMolecule_eq cluster

/-- Exact retained/base slot square, for every deleted cluster including
those represented solely by atom-free lines. -/
theorem retainedClusterBaseReader_mem_region_iff (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot Retained Hprev))
    (cluster : Definition57ExactCluster (Retained).1) :
    link.retainedClusterBaseReader cluster ∈ link.retainedOwnerBaseRegion Hprev part ↔
      definition57ExactComponentOfCluster (Retained).1 cluster ∈
        definition514ActualComponentSet Retained Hprev part := by
  rw [link.mem_retainedOwnerBaseRegion_iff,
    link.graphComponentOwner_retainedClusterBaseReader,
    definition514ActualComponentOwner_eq_iff]
  exact ⟨fun member => member.2,
    fun member => ⟨link.retainedClusterBaseReader_mem_rootedComponentUnion cluster, member⟩⟩

/-- The stored original AL-prime owner is equivalent to BOTH original
endpoints lying in the exact retained slot region, including `none`. -/
theorem allowedPrime_internal_retainedOwnerBaseRegion_iff (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot Retained Hprev))
    (index : Definition510AllowedPrimeIndex Base s_le_N parameters.Lambda
      split.two_le_Lambda Forest) :
    (∀ cluster ∈ (Data).clusterGraph.endpoints index.1,
      cluster ∈ link.retainedOwnerBaseRegion Hprev part) ↔
      link.realization.allowedPrimeComponentPart Hprev index = part := by
  classical
  have rooted : ∀ cluster ∈ (Data).clusterGraph.endpoints index.1,
      cluster ∈ (Data).rootedComponentUnion (Forest).1 := by
    obtain ⟨root, first, firstRooted, second, secondRooted, joins⟩ :=
      link.realization.allowedPrime_internalToRootedComponent index
    intro cluster member
    change (Data).clusterGraph.endpoints index.1 = Sym2.mk first second at joins
    rw [joins, Sym2.mem_iff] at member
    rcases member with rfl | rfl
    · exact ((Data).mem_rootedComponentUnion_iff (Forest).1 _).mpr ⟨root, firstRooted⟩
    · exact ((Data).mem_rootedComponentUnion_iff (Forest).1 _).mpr ⟨root, secondRooted⟩
  constructor
  · intro internal
    apply (link.allowedPrime_internal_ownedComponentRegion_iff Hprev part index).mp
    intro cluster member
    exact (Finset.mem_inter.mp (internal cluster member)).2
  · intro ownerEqual cluster member
    apply Finset.mem_inter.mpr
    exact ⟨rooted cluster member,
      (link.allowedPrime_internal_ownedComponentRegion_iff Hprev part index).mpr
        ownerEqual cluster member⟩

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
