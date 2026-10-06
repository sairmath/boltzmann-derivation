module

public import Boltzmann.HardSphere.ComponentRestrictionJoinedPairEmbedding

/-!
# The literal selected-component fiber of joined cluster-edge pairs

The target of the equivalence is defined independently of the restriction
map: every actual endpoint cluster of the ORIGINAL source pair must have
its complete-component owner in the specified finset. It is not defined
as a range or by existence of a local pair.

For surjectivity, an actual source joining O-atom is retained because one
of its actual bottom-port edges belongs to a selected component. Its exact
inverse O-atom under the restriction supplies the local pair. The full
unordered edge-pair theorem, including raw maximal-segment identities,
proves the desired image equality. O-atom witnesses do not add multiplicity.

This is a generic exact carrier equivalence, not a local forest or physical
interaction statement. Empty selections require no additional hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {ell : ℕ}

/-- The literal selected-component condition on an ORIGINAL joined pair:
every actual endpoint cluster belongs to a selected complete component. -/
def Definition57ExactJoinedClusterEdgePairInComponents
    (M : Definition57OneLayerMolecule ell)
    (components : Finset M.molecule.data.incidence.MoleculeComponent)
    (pair : Definition57ExactJoinedClusterEdgePair M) : Prop :=
  ∀ endpoint ∈ pair.1,
    M.molecule.data.incidence.deletedClusterToMoleculeComponent endpoint.1 ∈ components

variable {source target : Definition57OneLayerMolecule ell}
    {components : Finset source.molecule.data.incidence.MoleculeComponent}
    (realization : ComponentRestrictionRealization source.molecule.data
      target.molecule.data components)

/-- Every endpoint of an embedded local pair has its literal original
complete-component owner in the selection. -/
theorem definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource_inComponents
    (pair : Definition57ExactJoinedClusterEdgePair target) :
    Definition57ExactJoinedClusterEdgePairInComponents source components
      (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource realization pair) := by
  intro endpoint hmem
  change endpoint ∈ Sym2.map
    (definition57ExactClusterEdgeEmbeddingSelectedSource realization) pair.1 at hmem
  obtain ⟨localEndpoint, _hlocal, rfl⟩ := Sym2.mem_map.mp hmem
  exact (realization.deletedClusterEquivSelectedSource localEndpoint.1).2

private theorem joinedPair_distinct_reflect
    (pair : Sym2 (Definition57ExactClusterEdge target))
    (hdistinct : Definition57ExactClusterEdgePairIsDistinct source
      (Sym2.map (definition57ExactClusterEdgeEmbeddingSelectedSource realization) pair)) :
    Definition57ExactClusterEdgePairIsDistinct target pair := by
  induction pair using Sym2.inductionOn with
  | _ first second =>
    refine ⟨first, second, ?_, rfl⟩
    intro howner
    have hloop :
        Sym2.map (fun endpoint : Definition57ExactClusterEdge source => endpoint.1)
            (Sym2.map (definition57ExactClusterEdgeEmbeddingSelectedSource realization)
              (Sym2.mk first second)) =
          Sym2.mk (realization.deletedClusterEquivSelectedSource second.1).1
            (realization.deletedClusterEquivSelectedSource second.1).1 := by
      simp only [Sym2.map_mk]
      change Sym2.mk (realization.deletedClusterEquivSelectedSource first.1).1
          (realization.deletedClusterEquivSelectedSource second.1).1 = _
      rw [howner]
    exact (definition57ExactClusterEdgePair_not_distinct_of_cluster_loop source
      _ _ hloop) hdistinct

/-- Every ORIGINAL joined pair whose endpoint owners are selected comes
from a genuine local joined pair. The local witness is obtained from an
actual retained source joining O-atom, not postulated as a fiber condition. -/
theorem definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource_exists_preimage
    (pair : Definition57ExactJoinedClusterEdgePair source)
    (hselected : Definition57ExactJoinedClusterEdgePairInComponents source components pair) :
    ∃ localPair : Definition57ExactJoinedClusterEdgePair target,
      definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource realization localPair =
        pair := by
  obtain ⟨sourceAtom, hsourceAtom⟩ := pair.2.2
  change definition57ExactOAtomClusterEdgePair source sourceAtom = pair.1 at hsourceAtom
  let ports := source.molecule.data.incidence.bottomPortPair
    source.molecule.wellFormed.atomsHaveTwoBottomPorts sourceAtom.1.1
  have hfirstMem : definition57ExactClusterEdgeOfBottomPort source ports.first ∈ pair.1 := by
    rw [← hsourceAtom, definition57ExactOAtomClusterEdgePair_eq_pair source sourceAtom ports]
    exact Sym2.mem_mk_left _ _
  have hfirstSelected := hselected
    (definition57ExactClusterEdgeOfBottomPort source ports.first) hfirstMem
  have hedgeSelected : source.molecule.data.EdgeInMoleculeComponents components
      (source.molecule.data.incidence.portEdge ports.first) := by
    change source.molecule.data.incidence.deletedClusterToMoleculeComponent
      (source.molecule.data.incidence.deletedClusterOfEdge
        (source.molecule.data.incidence.portEdge ports.first)) ∈ components at hfirstSelected
    change source.molecule.data.incidence.moleculeComponentOfEdge
      (source.molecule.data.incidence.portEdge ports.first) ∈ components
    simpa only [RawIncidence.deletedClusterToMoleculeComponent_deletedClusterOfEdge]
      using hfirstSelected
  have hatomSelected : sourceAtom.1.1 ∈
      source.molecule.data.atomsInMoleculeComponents components := by
    apply (source.molecule.data.mem_atomsInMoleculeComponents_iff components sourceAtom.1.1).mpr
    exact ⟨source.molecule.data.incidence.portEdge ports.first, .bottom,
      hedgeSelected, RawIncidence.edgeAtAtomOnBottom_portEdge ports.first_mem⟩
  let selectedAtom : ComponentRestrictionOAtom source.molecule.data components :=
    ⟨sourceAtom.1, hatomSelected⟩
  let localAtom : Definition57LayerOAtom target :=
    target.layerOAtom (realization.oAtomEquivSelectedSource.symm selectedAtom)
  have hatom : definition57ExactLayerOAtomSelectedSource realization localAtom =
      sourceAtom := by
    apply Subtype.ext
    change (realization.oAtomEquivSelectedSource
      (realization.oAtomEquivSelectedSource.symm selectedAtom)).1 = sourceAtom.1
    exact congrArg
      (fun atom : ComponentRestrictionOAtom source.molecule.data components => atom.1)
      (realization.oAtomEquivSelectedSource.apply_symm_apply selectedAtom)
  have hfullPair := definition57ExactOAtomClusterEdgePair_selectedSource realization localAtom
  rw [hatom, hsourceAtom] at hfullPair
  have hdistinct : Definition57ExactClusterEdgePairIsDistinct target
      (definition57ExactOAtomClusterEdgePair target localAtom) := by
    apply joinedPair_distinct_reflect realization
    rw [hfullPair]
    exact pair.2.1
  let localPair := definition57ExactJoinedClusterEdgePairOfOAtom target localAtom hdistinct
  refine ⟨localPair, Subtype.ext ?_⟩
  exact hfullPair

/-- Exact image characterization by the independent, literal component
condition on every source endpoint; no range-defined fiber is used. -/
theorem definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource_mem_range_iff
    (pair : Definition57ExactJoinedClusterEdgePair source) :
    (∃ localPair : Definition57ExactJoinedClusterEdgePair target,
      definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource realization localPair = pair) ↔
      Definition57ExactJoinedClusterEdgePairInComponents source components pair := by
  constructor
  · rintro ⟨localPair, rfl⟩
    exact definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource_inComponents
      realization localPair
  · exact definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource_exists_preimage
      realization pair

/-- The actual local multiplicity-free indices are equivalent to the
ORIGINAL source indices with all endpoint component owners selected. -/
def definition57ExactJoinedClusterEdgePairEquivSelectedSource :
    Definition57ExactJoinedClusterEdgePair target ≃
      {pair : Definition57ExactJoinedClusterEdgePair source //
        Definition57ExactJoinedClusterEdgePairInComponents source components pair} :=
  Equiv.ofBijective
    (fun pair =>
      ⟨definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource realization pair,
        definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource_inComponents
          realization pair⟩)
    ⟨by
      intro first second heq
      exact (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource realization).injective
        (congrArg Subtype.val heq), by
      intro pair
      obtain ⟨localPair, hpair⟩ :=
        definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource_exists_preimage
          realization pair.1 pair.2
      exact ⟨localPair, Subtype.ext hpair⟩⟩

/-- The equivalence's underlying source index is the SAME actual embedding. -/
theorem definition57ExactJoinedClusterEdgePairEquivSelectedSource_apply
    (pair : Definition57ExactJoinedClusterEdgePair target) :
    (definition57ExactJoinedClusterEdgePairEquivSelectedSource realization pair).1 =
      definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource realization pair := rfl

/-- The equivalence keeps the full original unordered cluster-edge pair. -/
theorem definition57ExactJoinedClusterEdgePairEquivSelectedSource_val
    (pair : Definition57ExactJoinedClusterEdgePair target) :
    (definition57ExactJoinedClusterEdgePairEquivSelectedSource realization pair).1.1 =
      Sym2.map (definition57ExactClusterEdgeEmbeddingSelectedSource realization) pair.1 := rfl

end

end Boltzmann.HardSphere
