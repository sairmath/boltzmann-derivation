module

public import Boltzmann.HardSphere.Section5RetainedTerminalNaturality
public import Boltzmann.Combinatorics.Section5PenroseOrderedNaturality

/-!
# Retained AL-prime is independent of the discarded presentation

The independently computed local selection forests have already been
identified through physical retained-molecule isomorphism. Apply the
existing ordered Penrose naturality theorem to their complete possible-edge
sets and independently chosen forbidden regimes.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

@[reducible] private def allowedIsoComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _
@[reducible] private def allowedIsoOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _
@[reducible] private def allowedIsoRootFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _
@[reducible] private def allowedIsoComponentDecidableEq (M : LabeledMolecule) :
    DecidableEq M.data.incidence.MoleculeComponent := Classical.decEq _
attribute [local instance] allowedIsoComponentFintype allowedIsoOverlapFintype
  allowedIsoRootFintype allowedIsoComponentDecidableEq

private def physicalLabeledOrderedIso {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) (s : ℕ) :
    letI := definition510LabeledPossibleOverlapLinearOrder source
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder source s
    letI := definition510ExternalRootLineLinearOrder target s
    RootedTruncatedPenroseData.OrderedIso
      (definition510LabeledRootedTruncatedPenroseData source s)
      (definition510LabeledRootedTruncatedPenroseData target s) := by
  letI := definition510LabeledPossibleOverlapLinearOrder source
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder source s
  letI := definition510ExternalRootLineLinearOrder target s
  let carrier := physicalLabeledPenroseCarrierIso iso s
  exact {
    clusterEquiv := carrier.vertexEquiv
    edgeOrderIso := carrier.edgeOrderIso
    rootOrderIso := carrier.rootOrderIso
    connects_iff := carrier.clusterGraphIso.connects_iff
    rootCluster_map := carrier.rootCluster_map }

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  {first second : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  (iso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer first).molecule
    (retainedCanonicalOneLayer second).molecule)
  (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
    parameters.Lambda first.source.2.1.1)
  (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) s_le_N).AllRootComponentsSmall
    parameters.Lambda second.source.2.1.1)

/-- The complete AL-prime set depends only on the retained physical
molecule. No discarded data or regime-alignment hypothesis is required. -/
theorem retainedPhysicalAllowedPrime_physical_map :
    (retainedPhysicalAllowedPrime first firstSmall).map
        (physicalLabeledOverlapEquiv (retainedBasePhysicalIso iso)).toEmbedding =
      retainedPhysicalAllowedPrime second secondSmall := by
  letI : Fintype (retainedPhysicalBase first).data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (retainedPhysicalBase second).data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap (retainedPhysicalBase first)) := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap (retainedPhysicalBase second)) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine (retainedPhysicalBase first) s) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine (retainedPhysicalBase second) s) := Fintype.ofFinite _
  letI : DecidableEq (retainedPhysicalBase first).data.incidence.MoleculeComponent := Classical.decEq _
  letI : DecidableEq (retainedPhysicalBase second).data.incidence.MoleculeComponent := Classical.decEq _
  letI := definition510LabeledPossibleOverlapLinearOrder (retainedPhysicalBase first)
  letI := definition510LabeledPossibleOverlapLinearOrder (retainedPhysicalBase second)
  letI := definition510ExternalRootLineLinearOrder (retainedPhysicalBase first) s
  letI := definition510ExternalRootLineLinearOrder (retainedPhysicalBase second) s
  let ordered := physicalLabeledOrderedIso (retainedBasePhysicalIso iso) s
  have ambient : ordered.mapEdges Finset.univ = Finset.univ := by
    change Finset.univ.map ordered.edgeOrderIso.toEquiv.toEmbedding = Finset.univ
    exact Finset.map_univ_equiv _
  have forest : ordered.mapEdges (retainedPhysicalSelectionForest first firstSmall).1 =
      (retainedPhysicalSelectionForest second secondSmall).1 :=
    retainedPhysicalSelectionForest_physical_map iso firstSmall secondSmall
  apply Finset.ext
  intro overlap
  obtain ⟨original, rfl⟩ := (physicalLabeledOverlapEquiv (retainedBasePhysicalIso iso)).surjective overlap
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  exact (ordered.allowedPrime_mem_iff_of_forest_eq parameters.Lambda Finset.univ Finset.univ
    first.two_le_Lambda (retainedPhysicalSelectionForest first firstSmall)
    (retainedPhysicalSelectionForest second secondSmall) ambient forest original).symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
