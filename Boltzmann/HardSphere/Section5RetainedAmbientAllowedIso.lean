module

public import Boltzmann.HardSphere.Section5RetainedTerminalNaturality
public import Boltzmann.HardSphere.Section5RetainedAllowedNaturality

/-!
# Intrinsic retained AL-prime across distinct containing sectors

The existing terminal/allowed-set naturality API has both splits in one
ambient particle sector. Here the same complete-deletion normal-form and
ordered Penrose carrier producers are applied to two independently chosen
splits in distinct sectors. No dynamics is reproved or source forest alignment
assumed. The accepted same-sector implementation stays unchanged.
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

variable {N K ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N} {s_le_K : s ≤ K}
  {first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  {second : Definition510Equation525526PhysicalSplitBoundary K ell s parameters s_le_K}
  (iso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer first).molecule
    (retainedCanonicalOneLayer second).molecule)

private def ambientRetainedPhysicalNormalForm :
    AllODeletionIsoNormalFormWitness iso.dataIso
      (retainedCanonicalDeletion first).deletion (retainedCanonicalDeletion second).deletion :=
  Classical.choice (allODeletionIsoNormalFormCriterion_proved iso.dataIso
    (retainedCanonicalDeletion first).deletion (retainedCanonicalDeletion second).deletion)

/-- The complete physical terminal isomorphism is constructed from the
retained isomorphism alone. Both independent deletion choices are allowed. -/
def ambientRetainedBasePhysicalIso : PhysicalLabeledMoleculeIso
    (retainedPhysicalBase first) (retainedPhysicalBase second) :=
  (retainedCanonicalTerminalPhysicalIso first).symm.trans
    (((ambientRetainedPhysicalNormalForm iso).terminalPhysicalIso
      (fun line => (AllODeletion.physicalLabeledTarget_label_map
        (retainedCanonicalOneLayer first).molecule (retainedCanonicalDeletion first).deletion line).symm)
      (fun line => (AllODeletion.physicalLabeledTarget_label_map
        (retainedCanonicalOneLayer second).molecule (retainedCanonicalDeletion second).deletion line).symm)).trans
      (retainedCanonicalTerminalPhysicalIso second))

/-- The induced terminal isomorphism preserves every retained raw edge's
complete-deletion ancestry. -/
private theorem ambientRetainedBasePhysicalIso_edge
    (edge : (retainedCanonicalOneLayer first).molecule.data.incidence.Edge) :
    (ambientRetainedBasePhysicalIso iso).dataIso.incidenceIso.edgeEquiv
      ((retainedCanonicalTerminalPhysicalIso first).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (retainedCanonicalDeletion first).deletion edge)) =
      (retainedCanonicalTerminalPhysicalIso second).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (retainedCanonicalDeletion second).deletion
          (iso.dataIso.incidenceIso.edgeEquiv edge)) := by
  change (retainedCanonicalTerminalPhysicalIso second).dataIso.incidenceIso.edgeEquiv
    ((ambientRetainedPhysicalNormalForm iso).targetIso.incidenceIso.edgeEquiv
      ((retainedCanonicalTerminalPhysicalIso first).dataIso.incidenceIso.edgeEquiv.symm
        ((retainedCanonicalTerminalPhysicalIso first).dataIso.incidenceIso.edgeEquiv _))) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg (retainedCanonicalTerminalPhysicalIso second).dataIso.incidenceIso.edgeEquiv
    (Boltzmann.HardSphere.AllODeletionIsoNormalFormWitness.edgeMap_natural
      iso.dataIso (retainedCanonicalDeletion first).deletion (retainedCanonicalDeletion second).deletion
      (ambientRetainedPhysicalNormalForm iso) edge)

/-- Each independently computed terminal O pair transports through the
same physical normal form. -/
private theorem ambientRetainedTerminalPair_map
    (atom : Definition57LayerOAtom (retainedCanonicalOneLayer first)) :
    Sym2.map (ambientRetainedBasePhysicalIso iso).dataIso.incidenceIso.edgeEquiv
        (retainedCanonicalTerminalOAtomPair first atom) =
      retainedCanonicalTerminalOAtomPair second
        (definition57ExactLayerOAtomEquiv (source := retainedCanonicalOneLayer first)
          (target := retainedCanonicalOneLayer second) iso.dataIso.incidenceIso atom) := by
  unfold retainedCanonicalTerminalOAtomPair
  rw [Sym2.map_map]
  have maps :
      (fun edge => (ambientRetainedBasePhysicalIso iso).dataIso.incidenceIso.edgeEquiv
        ((retainedCanonicalTerminalPhysicalIso first).dataIso.incidenceIso.edgeEquiv
          (definition57AllODeletionEdgeMap (retainedCanonicalDeletion first).deletion edge))) =
      (fun edge => (retainedCanonicalTerminalPhysicalIso second).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (retainedCanonicalDeletion second).deletion
          (iso.dataIso.incidenceIso.edgeEquiv edge))) := by
    funext edge
    exact ambientRetainedBasePhysicalIso_edge iso edge
  change Sym2.map (fun edge => (ambientRetainedBasePhysicalIso iso).dataIso.incidenceIso.edgeEquiv
    ((retainedCanonicalTerminalPhysicalIso first).dataIso.incidenceIso.edgeEquiv
      (definition57AllODeletionEdgeMap (retainedCanonicalDeletion first).deletion edge))) _ = _
  rw [maps]
  change Sym2.map ((fun edge => (retainedCanonicalTerminalPhysicalIso second).dataIso.incidenceIso.edgeEquiv
    (definition57AllODeletionEdgeMap (retainedCanonicalDeletion second).deletion edge)) ∘
      iso.dataIso.incidenceIso.edgeEquiv) _ = _
  rw [← Sym2.map_map]
  exact congrArg
    (Sym2.map (fun edge => (retainedCanonicalTerminalPhysicalIso second).dataIso.incidenceIso.edgeEquiv
      (definition57AllODeletionEdgeMap (retainedCanonicalDeletion second).deletion edge)))
    (Boltzmann.HardSphere.RawIncidenceIso.oAtomBottomEdgePair_map iso.dataIso.incidenceIso
      (retainedCanonicalOneLayer first).molecule.wellFormed.atomsHaveTwoBottomPorts atom.1)

/-- The complete selection forests agree under the induced terminal
isomorphism. No source-forest or discarded-presentation alignment is assumed. -/
private theorem ambientRetainedForest_map
    (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
      parameters.Lambda first.source.2.1.1)
    (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) s_le_K).AllRootComponentsSmall
      parameters.Lambda second.source.2.1.1) :
    (retainedPhysicalSelectionForest first firstSmall).1.map
        (physicalLabeledOverlapEquiv (ambientRetainedBasePhysicalIso iso)).toEmbedding =
      (retainedPhysicalSelectionForest second secondSmall).1 := by
  apply Finset.ext
  intro overlap
  obtain ⟨original, rfl⟩ := (physicalLabeledOverlapEquiv (ambientRetainedBasePhysicalIso iso)).surjective overlap
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply,
    retainedPhysicalSelectionForest_mem_iff_ownOAtom first firstSmall,
    retainedPhysicalSelectionForest_mem_iff_ownOAtom second secondSmall]
  let atoms := definition57ExactLayerOAtomEquiv (source := retainedCanonicalOneLayer first)
    (target := retainedCanonicalOneLayer second) iso.dataIso.incidenceIso
  constructor
  · rintro ⟨atom, pair⟩
    refine ⟨atoms atom, ?_⟩
    rw [← ambientRetainedTerminalPair_map iso atom, pair, Sym2.map_mk]
    rfl
  · rintro ⟨atom, pair⟩
    obtain ⟨originalAtom, rfl⟩ := atoms.surjective atom
    refine ⟨originalAtom, ?_⟩
    apply Sym2.map.injective (ambientRetainedBasePhysicalIso iso).dataIso.incidenceIso.edgeEquiv.injective
    rw [ambientRetainedTerminalPair_map iso originalAtom, Sym2.map_mk]
    exact pair


variable {N K ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N} {s_le_K : s ≤ K}
  {first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  {second : Definition510Equation525526PhysicalSplitBoundary K ell s parameters s_le_K}
  (iso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer first).molecule
    (retainedCanonicalOneLayer second).molecule)
  (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
    parameters.Lambda first.source.2.1.1)
  (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) s_le_K).AllRootComponentsSmall
    parameters.Lambda second.source.2.1.1)

/-- The complete AL-prime set depends only on the retained physical
molecule. No discarded data or regime-alignment hypothesis is required. -/
theorem ambientRetainedAllowedPrime_map :
    (retainedPhysicalAllowedPrime first firstSmall).map
        (physicalLabeledOverlapEquiv (ambientRetainedBasePhysicalIso iso)).toEmbedding =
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
  let ordered := physicalLabeledOrderedIso (ambientRetainedBasePhysicalIso iso) s
  have ambient : ordered.mapEdges Finset.univ = Finset.univ := by
    change Finset.univ.map ordered.edgeOrderIso.toEquiv.toEmbedding = Finset.univ
    exact Finset.map_univ_equiv _
  have forest : ordered.mapEdges (retainedPhysicalSelectionForest first firstSmall).1 =
      (retainedPhysicalSelectionForest second secondSmall).1 :=
    ambientRetainedForest_map iso firstSmall secondSmall
  apply Finset.ext
  intro overlap
  obtain ⟨original, rfl⟩ := (physicalLabeledOverlapEquiv (ambientRetainedBasePhysicalIso iso)).surjective overlap
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  exact (ordered.allowedPrime_mem_iff_of_forest_eq parameters.Lambda Finset.univ Finset.univ
    first.two_le_Lambda (retainedPhysicalSelectionForest first firstSmall)
    (retainedPhysicalSelectionForest second secondSmall) ambient forest original).symm


end
end Boltzmann.HardSphere.Section5ActualAE.Topological
