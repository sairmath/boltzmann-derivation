module

public import Boltzmann.HardSphere.Section5RetainedBaseActualFactors
public import Boltzmann.HardSphere.RootedPenroseActualComponentOwner
public import Boltzmann.Combinatorics.RootedPenroseOwnerAllowedEquiv

/-!
# Actual marked C-base regions and their recomputed AL-prime product

The genuine physical split supplies the retained regular molecule and the
actual Definition-5.14 owner. Intersect ownership with the retained rooted
union: discarded rootless components are excluded even from the residual
slot. Each region has its own physical induced selection forest, forbidden
regime, AL-prime set and actual noninteraction factors. The complete product
recovers precisely the original source multiplier, at every initial input.

This is the C-base multiplier decomposition. Identifying these local bases
with the mixed marked components' complete deletion terminals and proving
the full signed operator decomposition are separate obligations.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction Boltzmann.Combinatorics
open scoped NNReal BigOperators
noncomputable section

@[reducible] private def markedBaseComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _
@[reducible] private def markedBaseOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _
@[reducible] private def markedBaseRootFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _
@[reducible] private def markedBaseComponentDecidableEq (M : LabeledMolecule) :
    DecidableEq M.data.incidence.MoleculeComponent := Classical.decEq _
attribute [local instance] markedBaseComponentFintype markedBaseOverlapFintype
  markedBaseRootFintype markedBaseComponentDecidableEq

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)

private abbrev Part := Option (Definition514SingleRoot (split.retainedOwnerMolecule small) Hprev)
local notation "sourceBase" => retainedBaseOriginal split
local notation "data" => definition510RootedTruncatedPenroseData sourceBase s_le_N
local notation "owner" => split.actualGraphComponentOwner small Hprev

/-- The exact original C-base region of an actual marked retained slot. -/
def markedActualBaseRegion (part : Part split small Hprev) : Finset (Definition510BaseCluster sourceBase) :=
  retainedBaseRegion split ∩ (data).ownedComponentRegion split.source.2.1.1 owner part

private theorem region_mem (part : Part split small Hprev) (cluster : Definition510BaseCluster sourceBase) :
    cluster ∈ markedActualBaseRegion split small Hprev part ↔
      cluster ∈ retainedBaseRegion split ∧ owner (((data).graphAt split.source.2.1.1).componentOf cluster) = part := by
  simp only [markedActualBaseRegion, Finset.mem_inter, (data).mem_ownedComponentRegion_iff]

private theorem region_closed (part : Part split small Hprev) {first second : Definition510BaseCluster sourceBase}
    (member : first ∈ markedActualBaseRegion split small Hprev part)
    (same : (data).SameComponentAt split.source.2.1.1 first second) :
    second ∈ markedActualBaseRegion split small Hprev part := by
  obtain ⟨rooted, owned⟩ := Finset.mem_inter.mp member
  apply Finset.mem_inter.mpr
  obtain ⟨root, rooted⟩ := ((data).mem_rootedComponentUnion_iff _ _).mp rooted
  exact ⟨((data).mem_rootedComponentUnion_iff _ _).mpr
    ⟨root, (data).rootComponentVertices_closed _ root rooted same⟩,
    (data).ownedComponentRegion_closed _ owner part owned same⟩

/-- The region reads the same actual retained deleted clusters, including
isolated particle lines; its residual slot contains no discarded component. -/
theorem markedActualBaseRegion_cluster_iff (part : Part split small Hprev)
    (cluster : Definition57ExactCluster (split.retainedOwnerMolecule small).1) :
    split.trace.baseClusterEquivTargetDeletedCluster.symm
        (split.realization.retainedClusterEquivTargetRetainedCluster cluster).1 ∈
      markedActualBaseRegion split small Hprev part ↔
    definition57ExactComponentOfCluster (split.retainedOwnerMolecule small).1 cluster ∈
      definition514ActualComponentSet (split.retainedOwnerMolecule small) Hprev part := by
  rw [region_mem, split.actualGraphComponentOwner_retainedCluster_eq_iff small Hprev cluster part]
  have rooted := (split.trace.mem_targetRetainedDeletedClusters_iff_base_mem_rootedComponentUnion
    s_le_N (split.realization.retainedClusterEquivTargetRetainedCluster cluster).1).mp
      (split.realization.retainedClusterEquivTargetRetainedCluster cluster).2
  exact ⟨And.right, fun member => ⟨rooted, member⟩⟩

/-- The slot's literal physical C-base, with inherited original labels. -/
abbrev markedActualCBase (part : Part split small Hprev) :=
  (restrictedCBaseOneLayer sourceBase (markedActualBaseRegion split small Hprev part)).molecule

private abbrev restriction (part : Part split small Hprev) :=
  canonicalComponentRestrictionRealization (definition510BaseLabeledMolecule sourceBase).wellFormed
    (markedActualBaseRegion split small Hprev part)

private theorem labels (part : Part split small Hprev)
    (line : ComponentRestrictionLine sourceBase.1.data sourceBase.1.wellFormed.lineEndWellFormed
      (markedActualBaseRegion split small Hprev part)) :
    (markedActualCBase split small Hprev part).labels ((restriction split small Hprev part).lineEquiv line) =
      definition510BaseLineLabeling sourceBase line.1 :=
  componentRestrictionLabeling_naming (definition510BaseLabeledMolecule sourceBase)
    (markedActualBaseRegion split small Hprev part) line

/-- The selection forest is actually induced inside this physical slot. -/
def markedActualSelectionForest (part : Part split small Hprev) :=
  definition510RestrictionPhysicalInducedSelectionForest
    (N := N) (ell := ell) (s := s) (base := sourceBase)
    (target := markedActualCBase split small Hprev part)
    (selected := markedActualBaseRegion split small Hprev part)
    (restriction split small Hprev part) (labels split small Hprev part)
    s_le_N parameters.Lambda split.two_le_Lambda split.source.2.1
    (region_closed split small Hprev part) small

/-- Recompute every local allowed pair using the slot's own forbidden regime. -/
def markedActualAllowedPrime (part : Part split small Hprev) :
    Finset (Definition510LabeledPossibleOverlap (markedActualCBase split small Hprev part)) := by
  letI := definition510LabeledPossibleOverlapLinearOrder (markedActualCBase split small Hprev part)
  letI := definition510ExternalRootLineLinearOrder (markedActualCBase split small Hprev part) s
  let localData := definition510LabeledRootedTruncatedPenroseData (markedActualCBase split small Hprev part) s
  let forest := markedActualSelectionForest split small Hprev part
  exact penroseAllowedPrime Finset.univ forest.1
    (localData.forbiddenSet Finset.univ
      (localData.selectionForestRegime parameters.Lambda Finset.univ split.two_le_Lambda forest))
    (localData.discardedInternalEdges Finset.univ forest.1)

/-- Owner of the first original edge; allowed-pair locality gives the same owner at both ends. -/
def markedActualAllowedOwner (overlap : Definition510PossibleOverlap sourceBase) : Part split small Hprev :=
  owner (((data).graphAt split.source.2.1.1).componentOf (sourceBase.1.data.incidence.moleculeComponentOfEdge overlap.firstEdge))

private theorem internal_iff (part : Part split small Hprev)
    (overlap : Definition510PossibleOverlap sourceBase)
    (member : overlap ∈ definition510PenroseAllowedPrime sourceBase s_le_N parameters.Lambda split.two_le_Lambda split.source.2.1) :
    (∀ cluster ∈ (definition510PossibleOverlapGraph sourceBase).endpoints overlap,
      cluster ∈ markedActualBaseRegion split small Hprev part) ↔ markedActualAllowedOwner split small Hprev overlap = part := by
  have ends := split.allowedPrime_baseComponents small ⟨overlap, member⟩
  constructor
  · intro internal
    exact (region_mem split small Hprev part _).mp
      (internal _ (Sym2.mem_mk_left _ _)) |>.2
  · intro equal cluster endpoint
    change cluster ∈ Sym2.mk (sourceBase.1.data.incidence.moleculeComponentOfEdge overlap.firstEdge)
      (sourceBase.1.data.incidence.moleculeComponentOfEdge overlap.secondEdge) at endpoint
    rcases Sym2.mem_iff.mp endpoint with rfl | rfl
    · exact (region_mem split small Hprev part _).mpr ⟨ends.1, equal⟩
    · apply (region_mem split small Hprev part _).mpr
      refine ⟨ends.2.1, ?_⟩
      rw [← ends.2.2]
      exact equal

/-- The independently recomputed physical AL-prime is exactly the original
allowed pairs internal to this actual slot; no pair correspondence is assumed. -/
theorem markedActualAllowedPrime_map (part : Part split small Hprev) :
    (markedActualAllowedPrime split small Hprev part).map
        (restrictedCBasePairEmbedding sourceBase (markedActualBaseRegion split small Hprev part)) =
      (definition510PenroseAllowedPrime sourceBase s_le_N parameters.Lambda split.two_le_Lambda split.source.2.1).filter
        (fun overlap => markedActualAllowedOwner split small Hprev overlap = part) := by
  have mapped := definition510RestrictionPhysicalInducedAllowedPrime_map
    (N := N) (ell := ell) (s := s) (base := sourceBase)
    (target := markedActualCBase split small Hprev part)
    (selected := markedActualBaseRegion split small Hprev part)
    (restriction split small Hprev part) (labels split small Hprev part)
    s_le_N parameters.Lambda split.two_le_Lambda split.source.2.1
    (region_closed split small Hprev part) small
  change (markedActualAllowedPrime split small Hprev part).map
    (restrictedCBasePairEmbedding sourceBase (markedActualBaseRegion split small Hprev part)) = _ at mapped
  rw [mapped]
  apply Finset.filter_congr
  intro overlap member
  exact internal_iff split small Hprev part overlap member

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

/-- The slot's complete actual noninteraction multiplier. -/
def markedActualAllowedMultiplier (part : Part split small Hprev) : ℝ :=
  ∏ overlap ∈ markedActualAllowedPrime split small Hprev part,
    restrictedCBaseNoninteractionFactor sourceBase (markedActualBaseRegion split small Hprev part)
      parameters.Lambda parameters.Gamma hd positive tau initial overlap

/-- The original complete AL-prime multiplier is the product of the actual
slot multipliers on every input, including all off-support neutral factors. -/
theorem prod_markedActualAllowedMultiplier_eq_original :
    (∏ part : Part split small Hprev,
      markedActualAllowedMultiplier split small Hprev hd positive tau initial part) =
    ∏ overlap ∈ definition510PenroseAllowedPrime sourceBase s_le_N parameters.Lambda split.two_le_Lambda split.source.2.1,
      possibleOverlapNoninteractionFactor sourceBase hd positive parameters.Lambda parameters.Gamma tau overlap initial := by
  let weight := fun overlap => possibleOverlapNoninteractionFactor sourceBase hd positive
    parameters.Lambda parameters.Gamma tau overlap initial
  have localProduct (part : Part split small Hprev) :
      markedActualAllowedMultiplier split small Hprev hd positive tau initial part =
        ∏ overlap ∈ (definition510PenroseAllowedPrime sourceBase s_le_N parameters.Lambda
          split.two_le_Lambda split.source.2.1).filter (fun overlap => markedActualAllowedOwner split small Hprev overlap = part),
          weight overlap := by
    rw [← markedActualAllowedPrime_map split small Hprev part, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro overlap _
    exact restrictedCBaseNoninteractionFactor_eq_original sourceBase (markedActualBaseRegion split small Hprev part)
      parameters.Lambda parameters.Gamma hd positive tau initial overlap
  exact (Finset.prod_congr rfl (fun part _ => localProduct part)).trans
    (Finset.prod_fiberwise _ (markedActualAllowedOwner split small Hprev) weight)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
