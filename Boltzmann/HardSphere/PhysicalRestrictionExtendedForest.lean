module

public import Boltzmann.HardSphere.PhysicalRestrictionInducedForest
public import Boltzmann.Combinatorics.RootedPenroseInducedExtension

/-!
# Extend an actual physical retained forest to its full ambient C-base

The complement has no roots and no selected edges. The old physical
restriction decoder and the proved regular extension theorem construct the
ambient selection-range witness. No ambient forest or producing graph is
assumed. Raw overlap identities and physical orders remain unchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

@[reducible] private def extensionComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _
@[reducible] private def extensionOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _
@[reducible] private def extensionRootFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _
@[reducible] private def extensionComponentDecidableEq (M : LabeledMolecule) :
    DecidableEq M.data.incidence.MoleculeComponent := Classical.decEq _
attribute [local instance] extensionComponentFintype extensionOverlapFintype
  extensionRootFintype extensionComponentDecidableEq

variable {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {target : LabeledMolecule} {selected : Finset base.1.data.incidence.MoleculeComponent}
  (restriction : ComponentRestrictionRealization base.1.data target.data selected)
  (labels : ∀ line, target.labels (restriction.lineEquiv line) =
    definition510BaseLineLabeling base line.1)

/-- Decode a local possible pair to the same two original ambient edges. -/
def definition510RestrictionOverlapEmbedding :
    Definition510LabeledPossibleOverlap target ↪ Definition510PossibleOverlap base :=
  (definition510RestrictionPossibleOverlapEquivInduced restriction labels).toEmbedding.trans
    (Function.Embedding.subtype fun overlap : Definition510PossibleOverlap base =>
      ∀ component ∈ (definition510PossibleOverlapGraph base).endpoints overlap, component ∈ selected)

/-- Restricting the extended edge set recovers the complete local image. -/
theorem definition510Restriction_inducedEdges_map
    (s_le_N : s ≤ N) (F : Finset (Definition510LabeledPossibleOverlap target)) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    (definition510RootedTruncatedPenroseData base s_le_N).inducedEdges selected
        (F.map (definition510RestrictionOverlapEmbedding restriction labels)) =
      (definition510RestrictionPhysicalCarrierIso restriction labels s_le_N).mapEdges F := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
  ext edge
  rw [RootedTruncatedPenroseData.mem_inducedEdges_iff]
  constructor
  · intro member
    obtain ⟨localEdge, localMember, same⟩ := Finset.mem_map.mp member
    apply Finset.mem_map.mpr
    exact ⟨localEdge, localMember, Subtype.ext same⟩
  · intro member
    obtain ⟨localEdge, localMember, same⟩ := Finset.mem_map.mp member
    exact Finset.mem_map.mpr ⟨localEdge, localMember, congrArg Subtype.val same⟩

/-- The constructed ambient edge set contains no edge of the complement. -/
theorem definition510Restriction_mapped_edges_internal
    (F : Finset (Definition510LabeledPossibleOverlap target))
    (edge : Definition510PossibleOverlap base)
    (member : edge ∈ F.map (definition510RestrictionOverlapEmbedding restriction labels)) :
    ∀ component ∈ (definition510PossibleOverlapGraph base).endpoints edge, component ∈ selected := by
  obtain ⟨localEdge, _, rfl⟩ := Finset.mem_map.mp member
  exact (definition510RestrictionPossibleOverlapEquivInduced restriction labels localEdge).2

/-- A regular local selected forest extends to an ACTUAL ambient selected
forest whenever the retained component region contains every external root. -/
def definition510RestrictionPhysicalExtendedSelectionForest
    (s_le_N : s ≤ N) (Lambda : ℕ) (two : 2 ≤ Lambda)
    (roots : ∀ root : Definition510Root s,
      (definition510RootedTruncatedPenroseData base s_le_N).rootCluster root ∈ selected) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    (F : (definition510LabeledRootedTruncatedPenroseData target s).SelectionForest Lambda Finset.univ) →
    (definition510LabeledRootedTruncatedPenroseData target s).AllRootComponentsSmall Lambda F.1 →
    Definition510SelectionForest base s_le_N Lambda := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  intro F small
  let original := definition510RootedTruncatedPenroseData base s_le_N
  let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
  let extended := F.1.map (definition510RestrictionOverlapEmbedding restriction labels)
  have read : original.inducedEdges selected extended = iso.mapEdges F.1 :=
    definition510Restriction_inducedEdges_map restriction labels s_le_N F.1
  have inducedSmall : (original.inducedOn selected).AllRootComponentsSmall Lambda
      (original.inducedEdges selected extended) := by
    rw [read]
    exact (iso.allRootComponentsSmall_iff Lambda F.1).mpr small
  have fixed : (original.inducedOn selected).selection Lambda (original.inducedEdges selected extended) =
      original.inducedEdges selected extended := by
    rw [read, iso.selection_eq_map,
      (definition510LabeledRootedTruncatedPenroseData target s).selection_selectionForest_eq
        Lambda Finset.univ two F]
  refine ⟨extended, Finset.mem_image.mpr
    ⟨extended, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩⟩
  exact original.selection_eq_of_induced_fixed selected extended
    (definition510Restriction_mapped_edges_internal restriction labels F.1) roots inducedSmall fixed

end
end Boltzmann.HardSphere
