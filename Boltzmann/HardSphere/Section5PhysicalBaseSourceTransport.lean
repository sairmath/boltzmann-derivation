module

public import Boltzmann.HardSphere.Section5CreationChainBaseTransport
public import Boltzmann.HardSphere.Section5CreationChainEdgePairReadback
public import Boltzmann.HardSphere.Section5PhysicalPenroseAllowedNaturality

/-!
# Actual source transport to an isomorphic physical base

Reuse the existing ordered Penrose naturality on the genuine empty creation
sources. This transports every selected forest, including the truncated
regime. The existing base transport of actual surgeries and the original
edge-pair trace constructor then produce the transported source itself.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

private def emptySelectionForest {N ell s : ℕ}
    (base : Definition55FullOneLayerCMolecule N ell) (s_le_N : s ≤ N) (Lambda : ℕ) :
    Definition510SelectionForest base s_le_N Lambda := by
  refine ⟨∅, Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
  exact Finset.Subset.antisymm (definition510PenroseSelection_subset base s_le_N Lambda ∅)
    (Finset.empty_subset _)

private def emptyPhysicalSource {N ell s : ℕ} {parameters : Definition57Parameters}
    (base : Definition510Equation525PhysicalBase N ell parameters) (s_le_N : s ≤ N) :
    Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N := by
  let original := definition510Equation525PhysicalUnderlyingBase base
  let schedule : Definition510OverlapSchedule original ∅ := ⟨[], List.nodup_nil, rfl⟩
  exact ⟨base, emptySelectionForest original s_le_N parameters.Lambda,
    definition510BaseLabeledMolecule original, schedule, ⟨⟨.nil, .nil⟩⟩⟩

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (first second : Definition510Equation525PhysicalBase N ell parameters)
  (iso : PhysicalLabeledMoleculeIso
    (definition510BaseLabeledMolecule (definition510Equation525PhysicalUnderlyingBase first))
    (definition510BaseLabeledMolecule (definition510Equation525PhysicalUnderlyingBase second)))

private def emptyPhysicalSourceIso :
    Definition510Equation525PhysicalExtensionalSourcePresentationIso
      (emptyPhysicalSource first s_le_N) (emptyPhysicalSource second s_le_N) :=
  definition510Equation525PhysicalExtensionalSourcePresentationIsoOfCanonicalForestCompatible
    iso iso (by
      change Finset.map _ ∅ = ∅
      exact Finset.map_empty _)

/-- The existing ordered Penrose isomorphism, obtained from actual empty
sources rather than reimplementing its root, endpoint or ordering proofs. -/
def physicalBaseOrderedPenroseIso :
    RootedTruncatedPenroseData.OrderedIso
      (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase first) s_le_N)
      (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase second) s_le_N) :=
  (emptyPhysicalSourceIso (s_le_N := s_le_N) first second iso).section5_orderedPenroseIso

/-- Transport the actual selection-range forest using the already proved
ordered selection algorithm on the two original possible-overlap carriers. -/
def physicalBaseIsoForest
    (forest : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase first) s_le_N parameters.Lambda) :
    Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase second) s_le_N parameters.Lambda := by
  let ordered := physicalBaseOrderedPenroseIso (s_le_N := s_le_N) first second iso
  have ambient : ordered.mapEdges (definition510PossibleOverlapSet (definition510Equation525PhysicalUnderlyingBase first)) =
      definition510PossibleOverlapSet (definition510Equation525PhysicalUnderlyingBase second) := by
    change Finset.map ordered.edgeOrderIso.toEquiv.toEmbedding Finset.univ = Finset.univ
    simp
  refine ⟨Finset.map (definition510PossibleOverlapEquivOfPhysicalBaseIso iso).toEmbedding forest.1, ?_⟩
  have member := (ordered.mapSelectionForest parameters.Lambda
    (definition510PossibleOverlapSet (definition510Equation525PhysicalUnderlyingBase first)) forest).2
  change Finset.map (definition510PossibleOverlapEquivOfPhysicalBaseIso iso).toEmbedding forest.1 ∈
    (definition510RootedTruncatedPenroseData (definition510Equation525PhysicalUnderlyingBase second)
      s_le_N).selectionRange parameters.Lambda
        (ordered.mapEdges (definition510PossibleOverlapSet (definition510Equation525PhysicalUnderlyingBase first))) at member
  rw [ambient] at member
  exact member

private theorem taggedPairList
    {base : Definition55FullOneLayerCMolecule N ell} {target : LabeledMolecule}
    {chain : LabeledOCreationChain (definition510BaseLabeledMolecule base) target}
    {ordered : List (Definition510PossibleOverlap base)}
    (tagged : Definition510TaggedCreationChain base chain ordered) :
    chain.originalEdgePairs = ordered.map (fun overlap => Sym2.mk overlap.firstEdge overlap.secondEdge) := by
  induction tagged with
  | nil => rfl
  | @snoc current target chain ordered tagged overlap created firstEdge secondEdge ih =>
      simp only [LabeledOCreationChain.originalEdgePairs, List.map_append, List.map_cons, List.map_nil,
        ih, firstEdge, secondEdge]
      rfl

/-- Every original creation source transports to any physically isomorphic
base, preserving its target physical class. The target trace is constructed
from the SAME surgeries and the exact transported original edge pairs. -/
theorem physicalCreation_transportBaseIso
    (forest : Definition510SelectionForest (definition510Equation525PhysicalUnderlyingBase first) s_le_N parameters.Lambda)
    (target : Definition510Equation525PhysicalOrderedCreationTarget first s_le_N forest) :
    ∃ moved : Definition510Equation525PhysicalOrderedCreationTarget second s_le_N
        (physicalBaseIsoForest first second iso forest),
      Nonempty (PhysicalLabeledMoleculeIso target.1 moved.1) := by
  let original := definition510Equation525PhysicalUnderlyingBase first
  let renamed := definition510Equation525PhysicalUnderlyingBase second
  let overlaps := definition510PossibleOverlapEquivOfPhysicalBaseIso iso
  obtain ⟨schedule, ⟨trace⟩⟩ := target.2
  have originalPairs := taggedPairList trace.tagged
  have originalNodup : trace.chain.originalEdgePairs.Nodup := by
    rw [originalPairs]
    exact schedule.nodup.map (definition510PossibleOverlap_edgePair_injective original)
  have originalExact (pair : Sym2 original.1.data.incidence.Edge) :
      pair ∈ trace.chain.originalEdgePairs ↔
        ∃ overlap ∈ forest.1, Sym2.mk overlap.firstEdge overlap.secondEdge = pair := by
    rw [originalPairs]
    constructor
    · rintro member
      obtain ⟨overlap, member, equal⟩ := List.mem_map.mp member
      refine ⟨overlap, ?_, equal⟩
      rw [← schedule.toFinset_eq]
      exact List.mem_toFinset.mpr member
    · rintro ⟨overlap, member, equal⟩
      apply List.mem_map.mpr
      refine ⟨overlap, ?_, equal⟩
      apply List.mem_toFinset.mp
      rwa [schedule.toFinset_eq]
  obtain ⟨result, targetIso, chain, _edgeSquare, pairSquare⟩ := trace.chain.exists_transportBaseIso iso
  have noRepeatedPair : chain.originalEdgePairs.Nodup := by
    rw [pairSquare]
    exact originalNodup.map (Sym2.map.injective iso.dataIso.incidenceIso.edgeEquiv.injective)
  have exactPairs (pair : Sym2 renamed.1.data.incidence.Edge) :
      pair ∈ chain.originalEdgePairs ↔
        ∃ overlap ∈ (physicalBaseIsoForest first second iso forest).1,
          Sym2.mk overlap.firstEdge overlap.secondEdge = pair := by
    change pair ∈ chain.originalEdgePairs ↔
      ∃ overlap ∈ Finset.map overlaps.toEmbedding forest.1,
        Sym2.mk overlap.firstEdge overlap.secondEdge = pair
    rw [pairSquare]
    constructor
    · rintro member
      obtain ⟨oldPair, oldMember, equal⟩ := List.mem_map.mp member
      obtain ⟨overlap, member, originalEqual⟩ := (originalExact oldPair).mp oldMember
      refine ⟨overlaps overlap, Finset.mem_map.mpr ⟨overlap, member, rfl⟩, ?_⟩
      have read := congrArg (Sym2.map iso.dataIso.incidenceIso.edgeEquiv) originalEqual
      exact (Sym2.map_mk _ _ _).symm.trans (read.trans equal)
    · rintro ⟨overlap, member, equal⟩
      obtain ⟨old, oldMember, rfl⟩ := Finset.mem_map.mp member
      apply List.mem_map.mpr
      refine ⟨Sym2.mk old.firstEdge old.secondEdge, (originalExact _).mpr ⟨old, oldMember, rfl⟩, ?_⟩
      exact (Sym2.map_mk _ _ _).trans equal
  obtain ⟨newSchedule, newTrace, _sameMap⟩ := exists_originalCreationTrace_of_edgePairs
    renamed (physicalBaseIsoForest first second iso forest).1 chain noRepeatedPair exactPairs
  exact ⟨⟨result, newSchedule, ⟨newTrace⟩⟩, ⟨targetIso⟩⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
