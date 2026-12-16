module

public import Boltzmann.HardSphere.Section5MarkedActualAllowedNaturality
public import Boltzmann.HardSphere.Section5OrderedLabeledPenroseIso

/-!
# Actual marked AL-prime under the ordered maps needed by (5.61)

The actual component data map determines its terminal C-base map through
complete-deletion normal form. Literal line labels read through that map
transfer the supplied full line order and external-root membership. The
components' own O-atoms then transport their genuine selection forests and
complete AL-prime sets, without a separate alignment hypothesis.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

@[reducible] private def markedOrderedComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _
@[reducible] private def markedOrderedOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _
@[reducible] private def markedOrderedRootFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _
@[reducible] private def markedOrderedComponentDecidableEq (M : LabeledMolecule) :
    DecidableEq M.data.incidence.MoleculeComponent := Classical.decEq _
attribute [local instance] markedOrderedComponentFintype markedOrderedOverlapFintype
  markedOrderedRootFintype markedOrderedComponentDecidableEq
attribute [local instance] definition510LabeledPossibleOverlapLinearOrder
  definition510ExternalRootLineLinearOrder

private def carrierOrdered (source target : LabeledMolecule) (s t : ℕ)
    (carrier : RootedTruncatedPenroseData.CarrierIso
      (definition510LabeledRootedTruncatedPenroseData source s)
      (definition510LabeledRootedTruncatedPenroseData target t)) :
    RootedTruncatedPenroseData.OrderedIso
      (definition510LabeledRootedTruncatedPenroseData source s)
      (definition510LabeledRootedTruncatedPenroseData target t) := {
    clusterEquiv := carrier.vertexEquiv
    edgeOrderIso := carrier.edgeOrderIso
    rootOrderIso := carrier.rootOrderIso
    connects_iff := carrier.clusterGraphIso.connects_iff
    rootCluster_map := carrier.rootCluster_map }

private theorem carrier_allowed_map (source target : LabeledMolecule) (s t : ℕ)
    (carrier : RootedTruncatedPenroseData.CarrierIso
      (definition510LabeledRootedTruncatedPenroseData source s)
      (definition510LabeledRootedTruncatedPenroseData target t))
    (Lambda : ℕ) (two : 2 ≤ Lambda)
    (F : (definition510LabeledRootedTruncatedPenroseData source s).SelectionForest Lambda Finset.univ)
    (G : (definition510LabeledRootedTruncatedPenroseData target t).SelectionForest Lambda Finset.univ)
    (forest : F.1.map carrier.edgeOrderIso.toEquiv.toEmbedding = G.1) :
    (penroseAllowedPrime Finset.univ F.1
      ((definition510LabeledRootedTruncatedPenroseData source s).forbiddenSet Finset.univ
        ((definition510LabeledRootedTruncatedPenroseData source s).selectionForestRegime Lambda Finset.univ two F))
      ((definition510LabeledRootedTruncatedPenroseData source s).discardedInternalEdges Finset.univ F.1)).map
      carrier.edgeOrderIso.toEquiv.toEmbedding =
    penroseAllowedPrime Finset.univ G.1
      ((definition510LabeledRootedTruncatedPenroseData target t).forbiddenSet Finset.univ
        ((definition510LabeledRootedTruncatedPenroseData target t).selectionForestRegime Lambda Finset.univ two G))
      ((definition510LabeledRootedTruncatedPenroseData target t).discardedInternalEdges Finset.univ G.1) := by
  let ordered := carrierOrdered source target s t carrier
  have ambient : ordered.mapEdges Finset.univ = Finset.univ := by
    change Finset.univ.map carrier.edgeOrderIso.toEquiv.toEmbedding = Finset.univ
    exact Finset.map_univ_equiv _
  apply Finset.ext
  intro overlap
  obtain ⟨original, rfl⟩ := carrier.edgeOrderIso.toEquiv.surjective overlap
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  exact (ordered.allowedPrime_mem_iff_of_forest_eq Lambda Finset.univ Finset.univ two F G ambient forest original).symm

variable {N K ell s t : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N} {t_le_K : t ≤ K}
  {first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  {second : Definition510Equation525526PhysicalSplitBoundary K ell t parameters t_le_K}
  (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
    parameters.Lambda first.source.2.1.1)
  (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) t_le_K).AllRootComponentsSmall
    parameters.Lambda second.source.2.1.1)
  (firstH secondH : Finset ℕ)
  (firstRoots : Definition510Equation525PhysicalSourceHasPaperRoots first.source)
  (secondRoots : Definition510Equation525PhysicalSourceHasPaperRoots second.source)
  (firstPart : Option (Definition514SingleRoot ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH))
  (secondPart : Option (Definition514SingleRoot ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH))
  (iso : MoleculeDataIso
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.data
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule.data)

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
    AllODeletionIsoNormalFormWitness iso (firstDeletion).deletion (secondDeletion).deletion :=
  Classical.choice (allODeletionIsoNormalFormCriterion_proved iso (firstDeletion).deletion (secondDeletion).deletion)

/-- The complete-deletion normal form induces the actual C-base data map,
without assuming preservation of numeric particle labels. -/
def markedActualBaseDataIso : MoleculeDataIso (firstBase).data (secondBase).data :=
  (firstTerminal).dataIso.symm.trans
    ((normalForm firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso).targetIso.trans
      (secondTerminal).dataIso)

local notation "baseIso" =>
  markedActualBaseDataIso firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso

/-- The actual C-base map follows the same original component line through
both independently constructed complete deletions. This is the native
configuration reader required by the full AL-prime factor transport. -/
theorem markedActualBaseDataIso_line (line : (firstM).molecule.data.incidence.Line) :
    (baseIso).incidenceIso.lineEquiv
        ((firstTerminal).dataIso.incidenceIso.lineEquiv ((firstDeletion).deletion.lineEquiv line)) =
      (secondTerminal).dataIso.incidenceIso.lineEquiv
        ((secondDeletion).deletion.lineEquiv (iso.incidenceIso.lineEquiv line)) := by
  change (secondTerminal).dataIso.incidenceIso.lineEquiv
    ((normalForm firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso).targetIso.incidenceIso.lineEquiv
      ((firstTerminal).dataIso.incidenceIso.lineEquiv.symm
        ((firstTerminal).dataIso.incidenceIso.lineEquiv _))) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg (secondTerminal).dataIso.incidenceIso.lineEquiv
    ((normalForm firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso).lineEquiv_map line)

private theorem terminal_edge (edge : (firstM).molecule.data.incidence.Edge) :
    (baseIso).incidenceIso.edgeEquiv
        ((firstTerminal).dataIso.incidenceIso.edgeEquiv
          (definition57AllODeletionEdgeMap (firstDeletion).deletion edge)) =
      (secondTerminal).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (secondDeletion).deletion
          (iso.incidenceIso.edgeEquiv edge)) := by
  change (secondTerminal).dataIso.incidenceIso.edgeEquiv
    ((normalForm firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso).targetIso.incidenceIso.edgeEquiv
      ((firstTerminal).dataIso.incidenceIso.edgeEquiv.symm
        ((firstTerminal).dataIso.incidenceIso.edgeEquiv _))) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg (secondTerminal).dataIso.incidenceIso.edgeEquiv
    (Boltzmann.HardSphere.AllODeletionIsoNormalFormWitness.edgeMap_natural
      iso (firstDeletion).deletion (secondDeletion).deletion
      (normalForm firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso) edge)

private theorem terminal_pair (atom : Definition57LayerOAtom firstM) :
    Sym2.map (baseIso).incidenceIso.edgeEquiv
        (markedActualTerminalOAtomPair first firstSmall firstH firstRoots firstPart atom) =
      markedActualTerminalOAtomPair second secondSmall secondH secondRoots secondPart
        (definition57ExactLayerOAtomEquiv (source := firstM) (target := secondM)
          iso.incidenceIso atom) := by
  unfold markedActualTerminalOAtomPair
  erw [Sym2.map_map]
  have maps :
      (fun edge => (baseIso).incidenceIso.edgeEquiv
        ((firstTerminal).dataIso.incidenceIso.edgeEquiv
          (definition57AllODeletionEdgeMap (firstDeletion).deletion edge))) =
      (fun edge => (secondTerminal).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (secondDeletion).deletion
          (iso.incidenceIso.edgeEquiv edge))) := by
    funext edge
    exact terminal_edge firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso edge
  change Sym2.map (fun edge => (baseIso).incidenceIso.edgeEquiv
    ((firstTerminal).dataIso.incidenceIso.edgeEquiv
      (definition57AllODeletionEdgeMap (firstDeletion).deletion edge))) _ = _
  erw [maps]
  change Sym2.map ((fun edge => (secondTerminal).dataIso.incidenceIso.edgeEquiv
    (definition57AllODeletionEdgeMap (secondDeletion).deletion edge)) ∘ iso.incidenceIso.edgeEquiv) _ = _
  erw [← Sym2.map_map]
  exact congrArg
    (Sym2.map (fun edge => (secondTerminal).dataIso.incidenceIso.edgeEquiv
      (definition57AllODeletionEdgeMap (secondDeletion).deletion edge)))
    (Boltzmann.HardSphere.RawIncidenceIso.oAtomBottomEdgePair_map iso.incidenceIso
      (firstM).molecule.wellFormed.atomsHaveTwoBottomPorts atom.1)

private theorem base_label_read (line : (firstBase).data.incidence.Line) :
    let before := (firstDeletion).deletion.lineEquiv.symm
      ((firstTerminal).dataIso.incidenceIso.lineEquiv.symm line)
    (firstBase).labels line = (firstM).molecule.labels before ∧
      (secondBase).labels ((baseIso).incidenceIso.lineEquiv line) =
        (secondM).molecule.labels (iso.incidenceIso.lineEquiv before) := by
  dsimp only
  constructor
  · simpa only [Equiv.apply_symm_apply, AllODeletion.physicalLabeledTarget_label] using
      (firstTerminal).label_map ((firstTerminal).dataIso.incidenceIso.lineEquiv.symm line)
  · change (secondBase).labels
      ((secondTerminal).dataIso.incidenceIso.lineEquiv
        ((normalForm firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso).targetIso.incidenceIso.lineEquiv
          ((firstTerminal).dataIso.incidenceIso.lineEquiv.symm line))) = _
    rw [(secondTerminal).label_map]
    have natural :=
      (normalForm firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso).lineEquiv_map
        ((firstDeletion).deletion.lineEquiv.symm
          ((firstTerminal).dataIso.incidenceIso.lineEquiv.symm line))
    rw [Equiv.apply_symm_apply] at natural
    rw [natural, AllODeletion.physicalLabeledTarget_label_map]

local notation "baseRead" =>
  base_label_read firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso

variable
  (order : ∀ firstLine secondLine : (definition514ActualComponentOneLayerMolecule ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.data.incidence.Line,
    (definition514ActualComponentOneLayerMolecule ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule.labels (iso.incidenceIso.lineEquiv firstLine) <
        (definition514ActualComponentOneLayerMolecule ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule.labels (iso.incidenceIso.lineEquiv secondLine) ↔
      (definition514ActualComponentOneLayerMolecule ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.labels firstLine < (definition514ActualComponentOneLayerMolecule ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.labels secondLine)
  (rootMembership : ∀ line : (definition514ActualComponentOneLayerMolecule ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.data.incidence.Line,
    (definition514ActualComponentOneLayerMolecule ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule.labels (iso.incidenceIso.lineEquiv line) ∈ Finset.Icc 1 t ↔
      (definition514ActualComponentOneLayerMolecule ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.labels line ∈ Finset.Icc 1 s)

/-- The actual component line-order and external-root membership laws induce
an ordered carrier map on the independently computed C-bases. In particular,
the original root threshold may change from `s` to `t`. -/
def markedActualOrderedPenroseCarrierIso :
    letI := definition510LabeledPossibleOverlapLinearOrder firstBase
    letI := definition510LabeledPossibleOverlapLinearOrder secondBase
    letI := definition510ExternalRootLineLinearOrder firstBase s
    letI := definition510ExternalRootLineLinearOrder secondBase t
    RootedTruncatedPenroseData.CarrierIso
      (definition510LabeledRootedTruncatedPenroseData firstBase s)
      (definition510LabeledRootedTruncatedPenroseData secondBase t) :=
  orderedLabeledPenroseCarrierIso baseIso
    (fun firstLine secondLine => by
      rw [(baseRead firstLine).2, (baseRead secondLine).2,
        (baseRead firstLine).1, (baseRead secondLine).1]
      exact order _ _) s t
    (fun line => by
      rw [(baseRead line).2, (baseRead line).1]
      exact rootMembership _)

local notation "carrier" =>
  markedActualOrderedPenroseCarrierIso firstSmall secondSmall firstH secondH firstRoots secondRoots
    firstPart secondPart iso order rootMembership

private theorem overlap_pair (overlap : Definition510LabeledPossibleOverlap firstBase) :
    Sym2.map (baseIso).incidenceIso.edgeEquiv (Sym2.mk overlap.1.1.1 overlap.1.1.2) =
      Sym2.mk ((carrier).edgeOrderIso overlap).1.1.1
        ((carrier).edgeOrderIso overlap).1.1.2 := rfl

private theorem selection_forest_map :
    (markedActualSelectionForest (canonicalSourceSplit first) firstSmall firstH firstPart).1.map
        (carrier).edgeOrderIso.toEquiv.toEmbedding =
      (markedActualSelectionForest (canonicalSourceSplit second) secondSmall secondH secondPart).1 := by
  apply Finset.ext
  intro overlap
  obtain ⟨original, rfl⟩ := (carrier).edgeOrderIso.toEquiv.surjective overlap
  erw [Finset.mem_map_equiv, Equiv.symm_apply_apply,
    markedActualSelectionForest_mem_iff_ownOAtom first firstSmall firstH firstRoots firstPart,
    markedActualSelectionForest_mem_iff_ownOAtom second secondSmall secondH secondRoots secondPart]
  let atoms := definition57ExactLayerOAtomEquiv (source := firstM) (target := secondM) iso.incidenceIso
  constructor
  · rintro ⟨atom, pair⟩
    refine ⟨atoms atom, ?_⟩
    exact (terminal_pair firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso atom).symm.trans
      ((congrArg (Sym2.map (baseIso).incidenceIso.edgeEquiv) pair).trans
        (overlap_pair firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso order rootMembership original))
  · rintro ⟨atom, pair⟩
    obtain ⟨originalAtom, rfl⟩ := atoms.surjective atom
    refine ⟨originalAtom, ?_⟩
    apply Sym2.map.injective (baseIso).incidenceIso.edgeEquiv.injective
    exact (terminal_pair firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso originalAtom).trans
      (pair.trans (overlap_pair firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso order rootMembership original).symm)

/-- The full actual AL-prime set follows the ordered component map, even
when its numeric labels and root threshold change. Its own O-atoms supply
the forest map; no forest or allowed-set alignment is assumed. -/
theorem markedActualAllowedPrime_ordered_map :
    (markedActualAllowedPrime (canonicalSourceSplit first) firstSmall firstH firstPart).map
        (carrier).edgeOrderIso.toEquiv.toEmbedding =
      markedActualAllowedPrime (canonicalSourceSplit second) secondSmall secondH secondPart := by
  exact carrier_allowed_map firstBase secondBase s t carrier parameters.Lambda first.two_le_Lambda
    (markedActualSelectionForest (canonicalSourceSplit first) firstSmall firstH firstPart)
    (markedActualSelectionForest (canonicalSourceSplit second) secondSmall secondH secondPart)
    (selection_forest_map firstSmall secondSmall firstH secondH firstRoots secondRoots
      firstPart secondPart iso order rootMembership)

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
