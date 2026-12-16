module

public import Boltzmann.HardSphere.ComponentRestrictionClusterDeletedEdges
public import Boltzmann.Molecule.ComponentRestrictionWellFormed

/-!
# Actual O-atom edge pairs and joined-pair indices under restriction

The two actual bottom ports of every restricted O-atom decode to an
exhaustive pair of bottom ports at the original source atom. Applying the
proved cluster-owned edge reader therefore transports the entire unordered
edge pair, not only its two cluster owners. The total pair theorem includes
the same-cluster loop case.

Restricting this map to distinct joined cluster-edge pairs gives an
embedding of the genuine multiplicity-free equation-(5.10) indices. No
surjectivity assertion, independent pair presentation, reconstruction
comparison, or physical factor equality is added here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open ComponentRestrictionConstruction

noncomputable section

variable {ell : ℕ} {source target : Definition57OneLayerMolecule ell}
    {components : Finset source.molecule.data.incidence.MoleculeComponent}
    (realization : ComponentRestrictionRealization source.molecule.data
      target.molecule.data components)

private theorem restrictionPort_mem_bottomPorts_iff
    (atom : target.molecule.data.incidence.Atom)
    (port : target.molecule.data.incidence.Port) :
    (realization.portEquiv.symm port).1 ∈
        source.molecule.data.incidence.bottomPortsAt (realization.atomEquiv.symm atom).1 ↔
      port ∈ target.molecule.data.incidence.bottomPortsAt atom := by
  rw [source.molecule.data.incidence.mem_bottomPortsAt,
    target.molecule.data.incidence.mem_bottomPortsAt]
  have hatom := realization.portAtom_map (realization.portEquiv.symm port)
  have hside := realization.portSide_map (realization.portEquiv.symm port)
  rw [realization.portEquiv.apply_symm_apply] at hatom hside
  constructor
  · rintro ⟨hatomSource, hsideSource⟩
    have hretained : (realization.portEquiv.symm port).atom =
        realization.atomEquiv.symm atom := Subtype.ext hatomSource
    exact ⟨hatom.trans ((congrArg realization.atomEquiv hretained).trans
      (realization.atomEquiv.apply_symm_apply atom)), hside.trans hsideSource⟩
  · rintro ⟨hatomTarget, hsideTarget⟩
    have hretained : (realization.portEquiv.symm port).atom =
        realization.atomEquiv.symm atom := by
      apply realization.atomEquiv.injective
      rw [← hatom, realization.atomEquiv.apply_symm_apply]
      exact hatomTarget
    exact ⟨congrArg Subtype.val hretained, hside.symm.trans hsideTarget⟩

/-- The exhaustive source bottom-port pair obtained from a restricted pair. -/
def restrictionBottomPortPair
    {atom : target.molecule.data.incidence.Atom}
    (ports : target.molecule.data.incidence.BottomPortPair atom) :
    source.molecule.data.incidence.BottomPortPair
      (realization.atomEquiv.symm atom).1 := by
  classical
  exact {
    first := (realization.portEquiv.symm ports.first).1
    second := (realization.portEquiv.symm ports.second).1
    first_ne_second := by
      intro heq
      exact ports.first_ne_second (realization.portEquiv.symm.injective (Subtype.ext heq))
    exact_ports := by
      ext port
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hport
        let retained := portAtRetainedAtom components
          (realization.atomEquiv.symm atom) port
          ((source.molecule.data.incidence.mem_bottomPortsAt _ _).mp hport).1
        have hdecoded : (realization.portEquiv.symm
            (realization.portEquiv retained)).1 ∈
            source.molecule.data.incidence.bottomPortsAt
              (realization.atomEquiv.symm atom).1 := by
          rw [realization.portEquiv.symm_apply_apply]
          exact hport
        have htarget := (restrictionPort_mem_bottomPorts_iff realization atom
          (realization.portEquiv retained)).mp hdecoded
        rcases ports.eq_first_or_eq_second htarget with hfirst | hsecond
        · left
          have hdecode := congrArg
            (fun current => (realization.portEquiv.symm current).1) hfirst
          rw [realization.portEquiv.symm_apply_apply] at hdecode
          exact hdecode
        · right
          have hdecode := congrArg
            (fun current => (realization.portEquiv.symm current).1) hsecond
          rw [realization.portEquiv.symm_apply_apply] at hdecode
          exact hdecode
      · rintro (rfl | rfl)
        · exact (restrictionPort_mem_bottomPorts_iff realization atom ports.first).mpr
            ports.first_mem
        · exact (restrictionPort_mem_bottomPorts_iff realization atom ports.second).mpr
            ports.second_mem
  }

/-- A restricted layer O-atom is the actual retained source O-atom, regarded
in the source's unique physical layer by its proved one-layer condition. -/
def definition57ExactLayerOAtomSelectedSource
    (atom : Definition57LayerOAtom target) : Definition57LayerOAtom source :=
  source.layerOAtom (realization.oAtomEquivSelectedSource atom.1).1

/-- The layer-O-atom map has the literal inverse atom-carrier reader. -/
theorem definition57ExactLayerOAtomSelectedSource_val
    (atom : Definition57LayerOAtom target) :
    (definition57ExactLayerOAtomSelectedSource realization atom).1.1 =
      (realization.atomEquiv.symm atom.1.1).1 := rfl

/-- The complete unordered cluster-EDGE pair of each actual O-atom commutes
with restriction. No distinct-cluster hypothesis is imposed, so loops are
retained in this total statement. -/
theorem definition57ExactOAtomClusterEdgePair_selectedSource
    (atom : Definition57LayerOAtom target) :
    Sym2.map (definition57ExactClusterEdgeEmbeddingSelectedSource realization)
        (definition57ExactOAtomClusterEdgePair target atom) =
      definition57ExactOAtomClusterEdgePair source
        (definition57ExactLayerOAtomSelectedSource realization atom) := by
  let ports := target.molecule.data.incidence.bottomPortPair
    target.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  have htarget := definition57ExactOAtomClusterEdgePair_eq_pair target atom ports
  have hsource := definition57ExactOAtomClusterEdgePair_eq_pair source
    (definition57ExactLayerOAtomSelectedSource realization atom)
    (restrictionBottomPortPair realization ports)
  rw [htarget, hsource, Sym2.map_mk,
    definition57ExactClusterEdgeEmbeddingSelectedSource_ofBottomPort,
    definition57ExactClusterEdgeEmbeddingSelectedSource_ofBottomPort]
  rfl

/-- Distinct joined-pair membership maps to the original source: both raw
segment identities come from the full O-atom pair theorem, while distinct
cluster owners are reflected by the actual cluster equivalence. -/
theorem definition57ExactJoinedClusterEdgePairProperty_selectedSource
    {pair : Sym2 (Definition57ExactClusterEdge target)}
    (hpair : Definition57ExactJoinedClusterEdgePairProperty target pair) :
    Definition57ExactJoinedClusterEdgePairProperty source
      (Sym2.map (definition57ExactClusterEdgeEmbeddingSelectedSource realization) pair) := by
  obtain ⟨⟨first, second, hne, rfl⟩, atom, hatom⟩ := hpair
  refine ⟨⟨definition57ExactClusterEdgeEmbeddingSelectedSource realization first,
    definition57ExactClusterEdgeEmbeddingSelectedSource realization second, ?_,
    Sym2.map_mk _ _ _⟩,
    definition57ExactLayerOAtomSelectedSource realization atom, ?_⟩
  · intro howners
    apply hne
    apply realization.deletedClusterEquivSelectedSource.injective
    exact Subtype.ext howners
  · change definition57ExactOAtomClusterEdgePair source
      (definition57ExactLayerOAtomSelectedSource realization atom) = _
    rw [← definition57ExactOAtomClusterEdgePair_selectedSource realization atom, hatom]

/-- Genuine multiplicity-free joined-pair indices of a complete-component
restriction embed into the ORIGINAL joined-pair indices. O-atom witnesses
do not become extra index multiplicity, and no surjectivity is asserted. -/
def definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource :
    Definition57ExactJoinedClusterEdgePair target ↪
      Definition57ExactJoinedClusterEdgePair source where
  toFun pair :=
    ⟨Sym2.map (definition57ExactClusterEdgeEmbeddingSelectedSource realization) pair.1,
      definition57ExactJoinedClusterEdgePairProperty_selectedSource realization pair.2⟩
  inj' := by
    intro first second heq
    apply Subtype.ext
    exact Sym2.map.injective
      (definition57ExactClusterEdgeEmbeddingSelectedSource realization).injective
      (congrArg Subtype.val heq)

/-- Forgetting membership proofs gives the exact full unordered edge-pair
image, not merely its pair of deleted-cluster owners. -/
theorem definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource_val
    (pair : Definition57ExactJoinedClusterEdgePair target) :
    (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource realization pair).1 =
      Sym2.map (definition57ExactClusterEdgeEmbeddingSelectedSource realization) pair.1 := rfl

end

end Boltzmann.HardSphere
