module

public import Boltzmann.HardSphere.Section5OriginalSplitForestWeight
public import Boltzmann.HardSphere.PhysicalRestrictionOriginalAllowed

/-!
# Recompute the complete original AL-prime after discarding rootless components

Apply the published physical induced-forest and induced-AL-prime theorems
to the entire retained original base region. Existing regular AL-prime
endpoint locality removes the internal-edge filter, so every original
AL-prime edge is recovered. Both physical raw-edge identities are retained.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction Boltzmann.Combinatorics
noncomputable section

@[reducible] private def retainedBaseComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _
@[reducible] private def retainedBaseOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _
@[reducible] private def retainedBaseRootFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _
@[reducible] private def retainedBaseComponentDecidableEq (M : LabeledMolecule) :
    DecidableEq M.data.incidence.MoleculeComponent := Classical.decEq _
attribute [local instance] retainedBaseComponentFintype retainedBaseOverlapFintype
  retainedBaseRootFintype retainedBaseComponentDecidableEq

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

abbrev retainedBaseOriginal := definition510Equation525PhysicalUnderlyingBase split.source.1
private abbrev retainedBaseData := definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N
abbrev retainedBaseRegion := (retainedBaseData split).rootedComponentUnion split.source.2.1.1
local notation "sourceBase" => retainedBaseOriginal split
local notation "data" => retainedBaseData split
local notation "region" => retainedBaseRegion split

/-- The literal original retained C-base with unchanged physical labels. -/
abbrev retainedPhysicalBase := canonicalComponentRestrictionLabeledMolecule (definition510BaseLabeledMolecule sourceBase) region

abbrev retainedBaseRestriction :=
  canonicalComponentRestrictionRealization (definition510BaseLabeledMolecule sourceBase).wellFormed region

theorem retainedBase_labels (line : ComponentRestrictionLine (sourceBase).1.data
    (sourceBase).1.wellFormed.lineEndWellFormed region) :
    (retainedPhysicalBase split).labels ((retainedBaseRestriction split).lineEquiv line) =
      definition510BaseLineLabeling sourceBase line.1 :=
  componentRestrictionLabeling_naming (definition510BaseLabeledMolecule sourceBase) region line

private theorem retainedBase_closed {first second : Definition510BaseCluster sourceBase}
    (member : first ∈ region) (same : (data).SameComponentAt split.source.2.1.1 first second) : second ∈ region := by
  obtain ⟨root, member⟩ := ((data).mem_rootedComponentUnion_iff _ _).mp member
  exact ((data).mem_rootedComponentUnion_iff _ _).mpr
    ⟨root, (data).rootComponentVertices_closed _ root member same⟩

variable (small : (definition510RootedTruncatedPenroseData
  (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N).AllRootComponentsSmall
  parameters.Lambda split.source.2.1.1)

/-- The actual local selection forest is constructed by the published
induced algorithm, with the same external root labels and capacity. -/
def retainedPhysicalSelectionForest :=
  definition510RestrictionPhysicalInducedSelectionForest
    (N := N) (ell := ell) (s := s) (base := sourceBase)
    (target := retainedPhysicalBase split) (selected := region)
    (retainedBaseRestriction split) (retainedBase_labels split) s_le_N parameters.Lambda split.two_le_Lambda
    split.source.2.1 (retainedBase_closed split) small

/-- AL-prime recomputed using only the retained C-base and its own
constructed physical forest and independently selected forbidden regime. -/
def retainedPhysicalAllowedPrime : Finset (Definition510LabeledPossibleOverlap (retainedPhysicalBase split)) := by
  letI : Fintype (retainedPhysicalBase split).data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap (retainedPhysicalBase split)) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine (retainedPhysicalBase split) s) := Fintype.ofFinite _
  letI : DecidableEq (retainedPhysicalBase split).data.incidence.MoleculeComponent := Classical.decEq _
  letI := definition510LabeledPossibleOverlapLinearOrder (retainedPhysicalBase split)
  letI := definition510ExternalRootLineLinearOrder (retainedPhysicalBase split) s
  let localData := definition510LabeledRootedTruncatedPenroseData (retainedPhysicalBase split) s
  let localForest := retainedPhysicalSelectionForest split small
  exact penroseAllowedPrime Finset.univ localForest.1
    (localData.forbiddenSet Finset.univ
      (localData.selectionForestRegime parameters.Lambda Finset.univ split.two_le_Lambda localForest))
    (localData.discardedInternalEdges Finset.univ localForest.1)

/-- The original decoder retains both actual oriented raw-edge identities. -/
def retainedPhysicalPairEmbedding :
    Definition510LabeledPossibleOverlap (retainedPhysicalBase split) ↪ Definition510PossibleOverlap sourceBase :=
  (definition510RestrictionPossibleOverlapEquivInduced (retainedBaseRestriction split)
    (retainedBase_labels split)).toEmbedding.trans
    (Function.Embedding.subtype fun overlap : Definition510PossibleOverlap sourceBase =>
      ∀ component ∈ (definition510PossibleOverlapGraph sourceBase).endpoints overlap, component ∈ region)

/-- Deleting the discarded region and recomputing AL-prime recovers the
COMPLETE original set, not merely a supplied subset or selected O edges. -/
theorem retainedPhysicalAllowedPrime_map :
    (retainedPhysicalAllowedPrime split small).map (retainedPhysicalPairEmbedding split) =
      definition510PenroseAllowedPrime sourceBase s_le_N parameters.Lambda split.two_le_Lambda split.source.2.1 := by
  have read := definition510RestrictionPhysicalInducedAllowedPrime_map
    (N := N) (ell := ell) (s := s) (base := sourceBase)
    (target := retainedPhysicalBase split) (selected := region)
    (retainedBaseRestriction split) (retainedBase_labels split) s_le_N parameters.Lambda split.two_le_Lambda
    split.source.2.1 (retainedBase_closed split) small
  change (retainedPhysicalAllowedPrime split small).map (retainedPhysicalPairEmbedding split) = _ at read
  rw [read]
  apply Finset.filter_eq_self.mpr
  intro overlap member component endpoint
  have endpoints := split.allowedPrime_baseComponents small ⟨overlap, member⟩
  change component ∈ Sym2.mk
    ((sourceBase).1.data.incidence.moleculeComponentOfEdge overlap.firstEdge)
    ((sourceBase).1.data.incidence.moleculeComponentOfEdge overlap.secondEdge) at endpoint
  rcases Sym2.mem_iff.mp endpoint with rfl | rfl
  · exact endpoints.1
  · exact endpoints.2.1

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
