module

public import Boltzmann.HardSphere.Section5MarkedActualIntrinsicForest
public import Boltzmann.HardSphere.Section5RetainedAmbientAllowedIso

/-!
# Intrinsic AL-prime for actual marked components

Two actual marked components may occur in different original particle
sectors and different marked decompositions. Their physical isomorphism
induces a physical isomorphism of their independently constructed C-bases.
The complete-deletion normal form transports their own O-atom pairs, hence
their actual selection forests and complete AL-prime sets.

This supplies the terminal allowed-set identification needed for the actual
component weights in the nonconstant class sum. Neither forest alignment
nor allowed-pair alignment is an additional hypothesis.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

@[reducible] private def markedNaturalityComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _
@[reducible] private def markedNaturalityOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _
@[reducible] private def markedNaturalityRootFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _
@[reducible] private def markedNaturalityComponentDecidableEq (M : LabeledMolecule) :
    DecidableEq M.data.incidence.MoleculeComponent := Classical.decEq _
attribute [local instance] markedNaturalityComponentFintype markedNaturalityOverlapFintype
  markedNaturalityRootFintype markedNaturalityComponentDecidableEq

private theorem overlap_pair {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (overlap : Definition510LabeledPossibleOverlap source) :
    Sym2.map iso.dataIso.incidenceIso.edgeEquiv (Sym2.mk overlap.1.1.1 overlap.1.1.2) =
      Sym2.mk (physicalLabeledOverlapEquiv iso overlap).1.1.1
        (physicalLabeledOverlapEquiv iso overlap).1.1.2 := rfl

private def physicalOrderedIso {source target : LabeledMolecule}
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

variable {N K ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N} {s_le_K : s ≤ K}
  {first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  {second : Definition510Equation525526PhysicalSplitBoundary K ell s parameters s_le_K}
  (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
    parameters.Lambda first.source.2.1.1)
  (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) s_le_K).AllRootComponentsSmall
    parameters.Lambda second.source.2.1.1)
  (firstH secondH : Finset ℕ)
  (firstRoots : Definition510Equation525PhysicalSourceHasPaperRoots first.source)
  (secondRoots : Definition510Equation525PhysicalSourceHasPaperRoots second.source)
  (firstPart : Option (Definition514SingleRoot ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH))
  (secondPart : Option (Definition514SingleRoot ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH))
  (iso : PhysicalLabeledMoleculeIso
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule)

set_option quotPrecheck false in
local notation "firstM" => definition514ActualComponentOneLayerMolecule
  ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart
set_option quotPrecheck false in
local notation "secondM" => definition514ActualComponentOneLayerMolecule
  ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart
local notation "firstBase" => markedActualCBase (canonicalSourceSplit first) firstSmall firstH firstPart
local notation "secondBase" => markedActualCBase (canonicalSourceSplit second) secondSmall secondH secondPart
local notation "firstDeletion" => markedActualDeletion first firstSmall firstH firstRoots firstPart
local notation "secondDeletion" => markedActualDeletion second secondSmall secondH secondRoots secondPart
local notation "firstTerminal" => markedActualTerminalPhysicalIso first firstSmall firstH firstRoots firstPart
local notation "secondTerminal" => markedActualTerminalPhysicalIso second secondSmall secondH secondRoots secondPart

private def normalForm :
    AllODeletionIsoNormalFormWitness iso.dataIso (firstDeletion).deletion (secondDeletion).deletion :=
  Classical.choice (allODeletionIsoNormalFormCriterion_proved iso.dataIso (firstDeletion).deletion (secondDeletion).deletion)

/-- A physical isomorphism of the actual marked components constructs the
physical isomorphism of their independently computed terminal C-bases,
including when the two components belong to different ambient sectors. -/
def markedActualBasePhysicalIso : PhysicalLabeledMoleculeIso firstBase secondBase :=
  (firstTerminal).symm.trans
    (((normalForm firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso).terminalPhysicalIso
      (fun line => (AllODeletion.physicalLabeledTarget_label_map (firstM).molecule (firstDeletion).deletion line).symm)
      (fun line => (AllODeletion.physicalLabeledTarget_label_map (secondM).molecule (secondDeletion).deletion line).symm)).trans
      secondTerminal)

local notation "baseIso" =>
  markedActualBasePhysicalIso firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso

private theorem terminal_edge (edge : (firstM).molecule.data.incidence.Edge) :
    (baseIso).dataIso.incidenceIso.edgeEquiv
        ((firstTerminal).dataIso.incidenceIso.edgeEquiv
          (definition57AllODeletionEdgeMap (firstDeletion).deletion edge)) =
      (secondTerminal).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (secondDeletion).deletion
          (iso.dataIso.incidenceIso.edgeEquiv edge)) := by
  change (secondTerminal).dataIso.incidenceIso.edgeEquiv
    ((normalForm firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso).targetIso.incidenceIso.edgeEquiv
      ((firstTerminal).dataIso.incidenceIso.edgeEquiv.symm
        ((firstTerminal).dataIso.incidenceIso.edgeEquiv _))) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg (secondTerminal).dataIso.incidenceIso.edgeEquiv
    (Boltzmann.HardSphere.AllODeletionIsoNormalFormWitness.edgeMap_natural
      iso.dataIso (firstDeletion).deletion (secondDeletion).deletion
      (normalForm firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso) edge)

private theorem terminal_pair (atom : Definition57LayerOAtom firstM) :
    Sym2.map (baseIso).dataIso.incidenceIso.edgeEquiv
        (markedActualTerminalOAtomPair first firstSmall firstH firstRoots firstPart atom) =
      markedActualTerminalOAtomPair second secondSmall secondH secondRoots secondPart
        (definition57ExactLayerOAtomEquiv (source := firstM) (target := secondM)
          iso.dataIso.incidenceIso atom) := by
  unfold markedActualTerminalOAtomPair
  erw [Sym2.map_map]
  have maps :
      (fun edge => (baseIso).dataIso.incidenceIso.edgeEquiv
        ((firstTerminal).dataIso.incidenceIso.edgeEquiv
          (definition57AllODeletionEdgeMap (firstDeletion).deletion edge))) =
      (fun edge => (secondTerminal).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (secondDeletion).deletion
          (iso.dataIso.incidenceIso.edgeEquiv edge))) := by
    funext edge
    exact terminal_edge firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso edge
  change Sym2.map (fun edge => (baseIso).dataIso.incidenceIso.edgeEquiv
    ((firstTerminal).dataIso.incidenceIso.edgeEquiv
      (definition57AllODeletionEdgeMap (firstDeletion).deletion edge))) _ = _
  erw [maps]
  change Sym2.map ((fun edge => (secondTerminal).dataIso.incidenceIso.edgeEquiv
    (definition57AllODeletionEdgeMap (secondDeletion).deletion edge)) ∘ iso.dataIso.incidenceIso.edgeEquiv) _ = _
  erw [← Sym2.map_map]
  exact congrArg
    (Sym2.map (fun edge => (secondTerminal).dataIso.incidenceIso.edgeEquiv
      (definition57AllODeletionEdgeMap (secondDeletion).deletion edge)))
    (Boltzmann.HardSphere.RawIncidenceIso.oAtomBottomEdgePair_map iso.dataIso.incidenceIso
      (firstM).molecule.wellFormed.atomsHaveTwoBottomPorts atom.1)

private theorem selection_forest_map :
    (markedActualSelectionForest (canonicalSourceSplit first) firstSmall firstH firstPart).1.map
        (physicalLabeledOverlapEquiv baseIso).toEmbedding =
      (markedActualSelectionForest (canonicalSourceSplit second) secondSmall secondH secondPart).1 := by
  apply Finset.ext
  intro overlap
  obtain ⟨original, rfl⟩ := (physicalLabeledOverlapEquiv baseIso).surjective overlap
  erw [Finset.mem_map_equiv, Equiv.symm_apply_apply,
    markedActualSelectionForest_mem_iff_ownOAtom first firstSmall firstH firstRoots firstPart,
    markedActualSelectionForest_mem_iff_ownOAtom second secondSmall secondH secondRoots secondPart]
  let atoms := definition57ExactLayerOAtomEquiv (source := firstM) (target := secondM) iso.dataIso.incidenceIso
  constructor
  · rintro ⟨atom, pair⟩
    refine ⟨atoms atom, ?_⟩
    exact (terminal_pair firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso atom).symm.trans
      ((congrArg (Sym2.map (baseIso).dataIso.incidenceIso.edgeEquiv) pair).trans
        (overlap_pair baseIso original))
  · rintro ⟨atom, pair⟩
    obtain ⟨originalAtom, rfl⟩ := atoms.surjective atom
    refine ⟨originalAtom, ?_⟩
    apply Sym2.map.injective (baseIso).dataIso.incidenceIso.edgeEquiv.injective
    exact (terminal_pair firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso originalAtom).trans
      (pair.trans (overlap_pair baseIso original).symm)

/-- The complete actual marked AL-prime set depends only on its own
physical component. The terminal forest and forbidden regime are transported
from their proved intrinsic descriptions, without alignment assumptions. -/
theorem markedActualAllowedPrime_physical_map :
    (markedActualAllowedPrime (canonicalSourceSplit first) firstSmall firstH firstPart).map
        (physicalLabeledOverlapEquiv baseIso).toEmbedding =
      markedActualAllowedPrime (canonicalSourceSplit second) secondSmall secondH secondPart := by
  letI : Fintype (firstBase).data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (secondBase).data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap firstBase) := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap secondBase) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine firstBase s) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine secondBase s) := Fintype.ofFinite _
  letI : DecidableEq (firstBase).data.incidence.MoleculeComponent := Classical.decEq _
  letI : DecidableEq (secondBase).data.incidence.MoleculeComponent := Classical.decEq _
  letI := definition510LabeledPossibleOverlapLinearOrder firstBase
  letI := definition510LabeledPossibleOverlapLinearOrder secondBase
  letI := definition510ExternalRootLineLinearOrder firstBase s
  letI := definition510ExternalRootLineLinearOrder secondBase s
  let ordered := physicalOrderedIso baseIso s
  have ambient : ordered.mapEdges Finset.univ = Finset.univ := by
    change Finset.univ.map ordered.edgeOrderIso.toEquiv.toEmbedding = Finset.univ
    exact Finset.map_univ_equiv _
  have forest : ordered.mapEdges
      (markedActualSelectionForest (canonicalSourceSplit first) firstSmall firstH firstPart).1 =
      (markedActualSelectionForest (canonicalSourceSplit second) secondSmall secondH secondPart).1 :=
    selection_forest_map firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso
  apply Finset.ext
  intro overlap
  obtain ⟨original, rfl⟩ := (physicalLabeledOverlapEquiv baseIso).surjective overlap
  erw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  exact (ordered.allowedPrime_mem_iff_of_forest_eq parameters.Lambda Finset.univ Finset.univ
    first.two_le_Lambda
    (markedActualSelectionForest (canonicalSourceSplit first) firstSmall firstH firstPart)
    (markedActualSelectionForest (canonicalSourceSplit second) secondSmall secondH secondPart)
    ambient forest original).symm

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
