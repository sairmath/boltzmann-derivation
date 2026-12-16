module

public import Boltzmann.Molecule.ODeletionExactLayerAuxiliaryGraph

/-!
# An actual deletion leaves an off-site layer's auxiliary graph unchanged

Definition 12.8 / Proposition 12.9, proof Part 3, printed137--139: refining
different physical layers must retain the original inputs for each next
layer. Here the actual deleted O site is OUTSIDE the queried layer. Every
O atom of that layer survives, and the existing any-layer exact cluster
equivalence transports the auxiliary graph vertices. Transporting actual
bottom ports proves the complete unordered endpoint pair of each edge.

The graph isomorphism includes zero-C clusters and occurring empty lines;
it has no erased queried-layer edge. It implies forest equivalence with
no graph/endpoint/target-forest premise. This is not an assertion about
arbitrary edge relations, layer C-skeleton bonds, raw layer rank, or a
multi-layer trace. No existing siteInLayer hypothesis is deleted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Boltzmann.Combinatorics

noncomputable section

variable {source target : MoleculeData}

private def c2639_retainedAtom (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteOutside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (atom : source.LayerOAtom layer) : RetainedODeletionAtom deletion.site :=
  ⟨atom.val.val, fun equal => siteOutside
    ((congrArg source.layers.atomLayer equal).symm.trans atom.property)⟩

/-- Restrict the actual retained atom map to ALL O atoms in the queried
off-site layer. No queried-layer atom is removed and no new atom is chosen. -/
def exactLayerOAtomEquiv_of_site_ne (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteOutside : source.layers.atomLayer deletion.site.atom ≠ layer) :
    source.LayerOAtom layer ≃ target.LayerOAtom (AtomLayer.cast deletion.bounds_eq layer) where
  toFun atom :=
    ⟨⟨deletion.atomEquiv (c2639_retainedAtom deletion layer siteOutside atom),
      (deletion.atomKind_map _).trans atom.val.property⟩,
      (deletion.atomLayer_map _).trans
        (congrArg (AtomLayer.cast deletion.bounds_eq) atom.property)⟩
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
    exact ⟨⟨retained.val, kind⟩, inLayer⟩
  left_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    change (deletion.atomEquiv.symm (deletion.atomEquiv
      (c2639_retainedAtom deletion layer siteOutside atom))).val = atom.val.val
    exact congrArg Subtype.val (deletion.atomEquiv.symm_apply_apply _)
  right_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    exact deletion.atomEquiv.apply_symm_apply _

private def c2639_bottomPort (deletion : ODeletion source target)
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

private def c2639_bottomPair (deletion : ODeletion source target)
    (atom : RetainedODeletionAtom deletion.site)
    (pair : source.incidence.BottomPortPair atom.val) :
    target.incidence.BottomPortPair (deletion.atomEquiv atom) where
  first := (c2639_bottomPort deletion atom ⟨pair.first, pair.first_mem⟩).val
  second := (c2639_bottomPort deletion atom ⟨pair.second, pair.second_mem⟩).val
  first_ne_second := by
    intro equal
    exact pair.first_ne_second
      (congrArg Subtype.val (deletion.portEquiv.injective equal))
  exact_ports := by
    classical
    have different :
        (c2639_bottomPort deletion atom ⟨pair.first, pair.first_mem⟩).val ≠
          (c2639_bottomPort deletion atom ⟨pair.second, pair.second_mem⟩).val := by
      intro equal
      exact pair.first_ne_second
        (congrArg Subtype.val (deletion.portEquiv.injective equal))
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro port member
      rcases Finset.mem_insert.mp member with equal | equal
      · rw [equal]
        exact (c2639_bottomPort deletion atom ⟨pair.first, pair.first_mem⟩).property
      · rw [Finset.mem_singleton.mp equal]
        exact (c2639_bottomPort deletion atom ⟨pair.second, pair.second_mem⟩).property
    · rw [Finset.card_pair different]
      exact le_of_eq (deletion.targetWellFormed.atomsHaveTwoBottomPorts _)

private theorem c2639_bottomOwner_map (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteOutside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (atom : source.LayerOAtom layer)
    (port : source.ExactLayerOBottomPort layer atom) :
    target.exactLayerClusterOfOBottomPort deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerOAtomEquiv_of_site_ne layer siteOutside atom)
        (c2639_bottomPort deletion (c2639_retainedAtom deletion layer siteOutside atom) port) =
      deletion.exactLayerClusterEquiv layer
        (source.exactLayerClusterOfOBottomPort deletion.sourceWellFormed layer atom port) := by
  unfold MoleculeData.exactLayerClusterOfOBottomPort
  rw [deletion.exactLayerClusterEquiv_clusterOfLine]
  congr 1
  apply Subtype.ext
  change target.incidence.lineOfEdge (target.incidence.portEdge (deletion.portEquiv _)) =
    deletion.lineEquiv (source.incidence.lineOfEdge (source.incidence.portEdge port.val))
  rw [deletion.portEdge_map, deletion.lineOfEdge_map]

private theorem c2639_endpoints_map (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteOutside : source.layers.atomLayer deletion.site.atom ≠ layer)
    (atom : source.LayerOAtom layer) :
    target.exactLayerAuxiliaryClusterEndpoints deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerOAtomEquiv_of_site_ne layer siteOutside atom) =
      Sym2.map (deletion.exactLayerClusterEquiv layer)
        (source.exactLayerAuxiliaryClusterEndpoints deletion.sourceWellFormed layer atom) := by
  let retained := c2639_retainedAtom deletion layer siteOutside atom
  let pair := source.incidence.bottomPortPair
    deletion.sourceWellFormed.atomsHaveTwoBottomPorts atom.val.val
  rw [target.exactLayerAuxiliaryClusterEndpoints_eq_pair _ _ _
      (c2639_bottomPair deletion retained pair),
    source.exactLayerAuxiliaryClusterEndpoints_eq_pair _ _ _ pair]
  change Sym2.mk
      (target.exactLayerClusterOfOBottomPort deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerOAtomEquiv_of_site_ne layer siteOutside atom)
        (c2639_bottomPort deletion retained ⟨pair.first, pair.first_mem⟩))
      (target.exactLayerClusterOfOBottomPort deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerOAtomEquiv_of_site_ne layer siteOutside atom)
        (c2639_bottomPort deletion retained ⟨pair.second, pair.second_mem⟩)) = _
  rw [c2639_bottomOwner_map, c2639_bottomOwner_map]
  rfl

/-- An actual deletion in another physical layer leaves this layer's
auxiliary graph isomorphic, with the SAME actual cluster and atom maps.
All original O-edge identities and occurring empty clusters are retained. -/
def exactLayerAuxiliaryGraphIso_of_site_ne (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteOutside : source.layers.atomLayer deletion.site.atom ≠ layer) :
    FiniteUndirectedMultigraphIso
      (source.exactLayerAuxiliaryClusterMultigraph deletion.sourceWellFormed layer)
      (target.exactLayerAuxiliaryClusterMultigraph deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer)) where
  vertexEquiv := deletion.exactLayerClusterEquiv layer
  edgeEquiv := deletion.exactLayerOAtomEquiv_of_site_ne layer siteOutside
  endpoints_map := c2639_endpoints_map deletion layer siteOutside

/-- A different physical layer's auxiliary forest is preserved AND
reflected by the actual surgery; no target forest or graph law is supplied. -/
theorem exactLayerClusterGraphIsForest_iff_of_site_ne (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteOutside : source.layers.atomLayer deletion.site.atom ≠ layer) :
    source.ExactLayerClusterGraphIsForest deletion.sourceWellFormed layer ↔
      target.ExactLayerClusterGraphIsForest deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) :=
  (deletion.exactLayerAuxiliaryGraphIso_of_site_ne layer siteOutside).isForest_iff

end
end Boltzmann.Molecule.ODeletion
