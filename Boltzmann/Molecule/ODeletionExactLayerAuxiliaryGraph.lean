module

public import Boltzmann.Molecule.ODeletionExactLayerReaders
public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.Molecule.Section10.InitialLinkForestDeletion

/-!
# The actual fixed-layer auxiliary graph after one O-deletion

The target graph has the SAME original exact layer clusters transported by
C2600 and exactly the original layer O-edge identities other than the site.
Actual retained bottom ports transport the full unordered endpoint pair.
Consequently source forest status implies target forest status. No target
graph correspondence, target forest, or caller-supplied endpoint law is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Boltzmann.Combinatorics

noncomputable section
attribute [local instance] Classical.propDecidable

variable {source target : MoleculeData}

private def c2604_retainedAtom (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (atom : {atom : source.LayerOAtom layer // atom ∈ Finset.univ.erase
      (⟨⟨deletion.site.atom, deletion.site.isO⟩, siteInLayer⟩ : source.LayerOAtom layer)}) :
    RetainedODeletionAtom deletion.site :=
  ⟨atom.val.val.val, fun equal => (Finset.mem_erase.mp atom.property).1
    (Subtype.ext (Subtype.ext equal))⟩

/-- The actual retained-atom equivalence restricts to the physical layer's
literal O-edge carrier with exactly the original deletion site erased. -/
def exactLayerRetainedOAtomEquiv (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer) :
    {atom : source.LayerOAtom layer // atom ∈ Finset.univ.erase
      (⟨⟨deletion.site.atom, deletion.site.isO⟩, siteInLayer⟩ : source.LayerOAtom layer)} ≃
      target.LayerOAtom (AtomLayer.cast deletion.bounds_eq layer) where
  toFun atom :=
    ⟨⟨deletion.atomEquiv (c2604_retainedAtom deletion layer siteInLayer atom),
      (deletion.atomKind_map _).trans atom.val.val.property⟩,
      (deletion.atomLayer_map _).trans
        (congrArg (AtomLayer.cast deletion.bounds_eq) atom.val.property)⟩
  invFun atom := by
    let retained := deletion.atomEquiv.symm atom.val.val
    have kind : source.incidence.atomKind retained.val = .O := by
      have mapped := deletion.atomKind_map retained
      rw [Equiv.apply_symm_apply] at mapped
      exact mapped.symm.trans atom.val.property
    have inLayer : source.layers.atomLayer retained.val = layer := by
      have mapped := deletion.atomLayer_map retained
      rw [Equiv.apply_symm_apply, atom.property] at mapped
      apply Subtype.ext
      have values := congrArg Subtype.val mapped
      simpa only [AtomLayer.val_cast] using values.symm
    refine ⟨⟨⟨retained.val, kind⟩, inLayer⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro equal
    exact retained.property (congrArg (fun a : source.LayerOAtom layer => a.val.val) equal)
  left_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change (deletion.atomEquiv.symm (deletion.atomEquiv
      (c2604_retainedAtom deletion layer siteInLayer atom))).val = atom.val.val.val
    exact congrArg Subtype.val (deletion.atomEquiv.symm_apply_apply _)
  right_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    exact deletion.atomEquiv.apply_symm_apply _

private def c2604_bottomPort (deletion : ODeletion source target)
    (atom : RetainedODeletionAtom deletion.site)
    (port : {port // port ∈ source.incidence.bottomPortsAt atom.val}) :
    {port // port ∈ target.incidence.bottomPortsAt (deletion.atomEquiv atom)} := by
  have member := (source.incidence.mem_bottomPortsAt atom.val port.val).mp port.property
  let retained : RetainedODeletionPort deletion.site :=
    ⟨port.val, fun equal => atom.property (member.1.symm.trans equal)⟩
  refine ⟨deletion.portEquiv retained, (target.incidence.mem_bottomPortsAt _ _).mpr ⟨?_, ?_⟩⟩
  · rw [deletion.portAtom_map]
    exact congrArg deletion.atomEquiv (Subtype.ext member.1)
  · exact (deletion.portSide_map retained).trans member.2

private def c2604_bottomPair (deletion : ODeletion source target)
    (atom : RetainedODeletionAtom deletion.site)
    (pair : source.incidence.BottomPortPair atom.val) :
    target.incidence.BottomPortPair (deletion.atomEquiv atom) where
  first := (c2604_bottomPort deletion atom ⟨pair.first, pair.first_mem⟩).val
  second := (c2604_bottomPort deletion atom ⟨pair.second, pair.second_mem⟩).val
  first_ne_second := by
    intro equal
    exact pair.first_ne_second
      (congrArg Subtype.val (deletion.portEquiv.injective equal))
  exact_ports := by
    have different :
        (c2604_bottomPort deletion atom ⟨pair.first, pair.first_mem⟩).val ≠
          (c2604_bottomPort deletion atom ⟨pair.second, pair.second_mem⟩).val := by
      intro equal
      exact pair.first_ne_second
        (congrArg Subtype.val (deletion.portEquiv.injective equal))
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro port member
      rcases Finset.mem_insert.mp member with equal | equal
      · rw [equal]
        exact (c2604_bottomPort deletion atom ⟨pair.first, pair.first_mem⟩).property
      · rw [Finset.mem_singleton.mp equal]
        exact (c2604_bottomPort deletion atom ⟨pair.second, pair.second_mem⟩).property
    · rw [Finset.card_pair different]
      exact le_of_eq (deletion.targetWellFormed.atomsHaveTwoBottomPorts _)

private theorem c2604_bottomOwner_map (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (atom : {atom : source.LayerOAtom layer // atom ∈ Finset.univ.erase
      (⟨⟨deletion.site.atom, deletion.site.isO⟩, siteInLayer⟩ : source.LayerOAtom layer)})
    (port : source.ExactLayerOBottomPort layer atom.val) :
    target.exactLayerClusterOfOBottomPort deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerRetainedOAtomEquiv layer siteInLayer atom)
        (c2604_bottomPort deletion (c2604_retainedAtom deletion layer siteInLayer atom) port) =
      deletion.exactLayerClusterEquiv layer
        (source.exactLayerClusterOfOBottomPort deletion.sourceWellFormed layer atom.val port) := by
  unfold MoleculeData.exactLayerClusterOfOBottomPort
  rw [deletion.exactLayerClusterEquiv_clusterOfLine]
  congr 1
  apply Subtype.ext
  change target.incidence.lineOfEdge (target.incidence.portEdge (deletion.portEquiv _)) =
    deletion.lineEquiv (source.incidence.lineOfEdge (source.incidence.portEdge port.val))
  rw [deletion.portEdge_map, deletion.lineOfEdge_map]

/-- The actual graph edge keeps its complete unordered pair of exact cluster
owners through the real deletion maps, without ordering either chosen pair. -/
theorem exactLayerAuxiliaryClusterEndpoints_map (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (atom : {atom : source.LayerOAtom layer // atom ∈ Finset.univ.erase
      (⟨⟨deletion.site.atom, deletion.site.isO⟩, siteInLayer⟩ : source.LayerOAtom layer)}) :
    target.exactLayerAuxiliaryClusterEndpoints deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerRetainedOAtomEquiv layer siteInLayer atom) =
      Sym2.map (deletion.exactLayerClusterEquiv layer)
        (source.exactLayerAuxiliaryClusterEndpoints deletion.sourceWellFormed layer atom.val) := by
  let retained := c2604_retainedAtom deletion layer siteInLayer atom
  let pair := source.incidence.bottomPortPair
    deletion.sourceWellFormed.atomsHaveTwoBottomPorts atom.val.val.val
  rw [target.exactLayerAuxiliaryClusterEndpoints_eq_pair _ _ _
      (c2604_bottomPair deletion retained pair),
    source.exactLayerAuxiliaryClusterEndpoints_eq_pair _ _ _ pair]
  change Sym2.mk
      (target.exactLayerClusterOfOBottomPort deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerRetainedOAtomEquiv layer siteInLayer atom)
        (c2604_bottomPort deletion retained ⟨pair.first, pair.first_mem⟩))
      (target.exactLayerClusterOfOBottomPort deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerRetainedOAtomEquiv layer siteInLayer atom)
        (c2604_bottomPort deletion retained ⟨pair.second, pair.second_mem⟩)) = _
  rw [c2604_bottomOwner_map, c2604_bottomOwner_map]
  rfl

/-- The actual target physical-layer graph is carrier-exactly isomorphic to
the SAME original auxiliary graph with only the literal site O-edge erased. -/
def exactLayerAuxiliaryGraphIso (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer) :
    FiniteUndirectedMultigraphIso
      ((source.exactLayerAuxiliaryClusterMultigraph deletion.sourceWellFormed layer).edgeSubgraph
        (Finset.univ.erase
          (⟨⟨deletion.site.atom, deletion.site.isO⟩, siteInLayer⟩ : source.LayerOAtom layer)))
      (target.exactLayerAuxiliaryClusterMultigraph deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)) where
  vertexEquiv := deletion.exactLayerClusterEquiv layer
  edgeEquiv := deletion.exactLayerRetainedOAtomEquiv layer siteInLayer
  endpoints_map := deletion.exactLayerAuxiliaryClusterEndpoints_map layer siteInLayer

/-- A forest at the original physical layer remains a forest after the
actual deletion; target forest status is derived, not supplied. -/
theorem exactLayerClusterGraphIsForest_target (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (forest : source.ExactLayerClusterGraphIsForest deletion.sourceWellFormed layer) :
    target.ExactLayerClusterGraphIsForest deletion.targetWellFormed
      (AtomLayer.cast deletion.bounds_eq layer) := by
  apply (deletion.exactLayerAuxiliaryGraphIso layer siteInLayer).isForest_iff.mp
  exact Section10.initialLinkForest_edgeSubgraph_isForest _ forest _

end

end Boltzmann.Molecule.ODeletion
