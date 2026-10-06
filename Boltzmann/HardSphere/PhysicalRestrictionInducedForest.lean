module

public import Boltzmann.HardSphere.PhysicalRestrictionSelection
public import Boltzmann.Combinatorics.RootedPenroseInducedChosenRegime

/-!
# Constructing an actual physical local forest from an original forest

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47. Under original F-connectivity closure and original Case-1 smallness,
the generic inducedSelectionForest is already a proved actual range member.
The ALL-pair physical decoder maps the complete local ambient set exactly
onto the complete induced ambient set. Its inverse then yields an actual
physical local selection-range member, not a postulated local forest.

The same capacity and original raw-edge identities are retained. No
Case-2 deletion locality or dynamical factor identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

@[reducible] private def inducedPhysicalComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _

@[reducible] private def inducedPhysicalPossibleOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _

@[reducible] private def inducedPhysicalExternalRootFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _

@[reducible] private def inducedPhysicalComponentDecidableEq (M : LabeledMolecule) :
    DecidableEq M.data.incidence.MoleculeComponent := Classical.decEq _

attribute [local instance] inducedPhysicalComponentFintype
  inducedPhysicalPossibleOverlapFintype inducedPhysicalExternalRootFintype
  inducedPhysicalComponentDecidableEq

variable {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {target : LabeledMolecule}
    {selected : Finset base.1.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization base.1.data target.data selected)
    (labels : ∀ line, target.labels (restriction.lineEquiv line) =
      definition510BaseLineLabeling base line.1)

/-- ALL physical possible pairs map onto ALL original internal possible
pairs, not merely pairs that occur as selected edges or O-atom witnesses. -/
theorem definition510RestrictionPhysical_map_univ
    (s_le_N : s ≤ N) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    iso.mapEdges Finset.univ =
      (definition510RootedTruncatedPenroseData base s_le_N).inducedEdges selected
        (definition510PossibleOverlapSet base) := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
  apply Finset.ext
  intro edge
  rw [iso.mem_mapEdges_iff_source,
    (definition510RootedTruncatedPenroseData base s_le_N).mem_inducedEdges_iff]
  simp only [definition510PossibleOverlapSet, Finset.mem_univ]

/-- A physical local selected forest CONSTRUCTED from the original range
forest via the already proved component-closed Case-1 induced algorithm. -/
def definition510RestrictionPhysicalInducedSelectionForest
    (s_le_N : s ≤ N) (Lambda : ℕ) (two_le : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (closed : ∀ {first second : Definition510BaseCluster base}, first ∈ selected →
      (definition510RootedTruncatedPenroseData base s_le_N).SameComponentAt
        F.1 first second → second ∈ selected)
    (small : (definition510RootedTruncatedPenroseData base s_le_N
      ).AllRootComponentsSmall Lambda F.1) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    (definition510LabeledRootedTruncatedPenroseData target s
      ).SelectionForest Lambda Finset.univ := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
  let original := definition510RootedTruncatedPenroseData base s_le_N
  let inducedF := original.inducedSelectionForest selected Lambda
    (definition510PossibleOverlapSet base) two_le F closed small
  refine ⟨iso.unmapEdges inducedF.1, ?_⟩
  apply (definition510RestrictionPhysicalSelectionRange_mem_iff restriction labels
    s_le_N Lambda Finset.univ (iso.unmapEdges inducedF.1)).mp
  rw [iso.mapEdges_unmapEdges,
    definition510RestrictionPhysical_map_univ restriction labels s_le_N]
  exact inducedF.2

/-- Reading the constructed local forest decodes precisely the original
forest's internal edges through the actual ALL-pair inverse. -/
@[simp] theorem definition510RestrictionPhysicalInducedSelectionForest_val
    (s_le_N : s ≤ N) (Lambda : ℕ) (two_le : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (closed : ∀ {first second : Definition510BaseCluster base}, first ∈ selected →
      (definition510RootedTruncatedPenroseData base s_le_N).SameComponentAt
        F.1 first second → second ∈ selected)
    (small : (definition510RootedTruncatedPenroseData base s_le_N
      ).AllRootComponentsSmall Lambda F.1) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    (definition510RestrictionPhysicalInducedSelectionForest restriction labels s_le_N
      Lambda two_le F closed small).1 =
      iso.unmapEdges ((definition510RootedTruncatedPenroseData base s_le_N
        ).inducedEdges selected F.1) := rfl

/-- Mapping the constructed physical forest back recovers the exact
restricted ORIGINAL forest, not only an isomorphic forest or edge count. -/
theorem definition510RestrictionPhysicalInducedSelectionForest_map_val
    (s_le_N : s ≤ N) (Lambda : ℕ) (two_le : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (closed : ∀ {first second : Definition510BaseCluster base}, first ∈ selected →
      (definition510RootedTruncatedPenroseData base s_le_N).SameComponentAt
        F.1 first second → second ∈ selected)
    (small : (definition510RootedTruncatedPenroseData base s_le_N
      ).AllRootComponentsSmall Lambda F.1) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    iso.mapEdges (definition510RestrictionPhysicalInducedSelectionForest restriction labels
      s_le_N Lambda two_le F closed small).1 =
      (definition510RootedTruncatedPenroseData base s_le_N).inducedEdges selected F.1 := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  rw [definition510RestrictionPhysicalInducedSelectionForest_val]
  exact (definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    ).mapEdges_unmapEdges _

end

end Boltzmann.HardSphere
