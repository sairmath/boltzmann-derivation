module

public import Boltzmann.HardSphere.Section5RetainedIntrinsicForest
public import Boltzmann.HardSphere.Section5PhysicalLabeledPenroseIso

/-!
# The retained terminal and its selected forest depend only on the retained molecule

Complete-deletion normal form transports a physical isomorphism of retained
molecules to their C-terminals. The exact O-pair characterization then
transports the constructed selection forests, without relating either
discarded component or original full-base presentation.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  {first second : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  (iso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer first).molecule
    (retainedCanonicalOneLayer second).molecule)

private def retainedPhysicalNormalForm :
    AllODeletionIsoNormalFormWitness iso.dataIso
      (retainedCanonicalDeletion first).deletion (retainedCanonicalDeletion second).deletion :=
  Classical.choice (allODeletionIsoNormalFormCriterion_proved iso.dataIso
    (retainedCanonicalDeletion first).deletion (retainedCanonicalDeletion second).deletion)

/-- The complete physical terminal isomorphism is constructed from the
retained isomorphism alone. Both independent deletion choices are allowed. -/
def retainedBasePhysicalIso : PhysicalLabeledMoleculeIso
    (retainedPhysicalBase first) (retainedPhysicalBase second) :=
  (retainedCanonicalTerminalPhysicalIso first).symm.trans
    (((retainedPhysicalNormalForm iso).terminalPhysicalIso
      (fun line => (AllODeletion.physicalLabeledTarget_label_map
        (retainedCanonicalOneLayer first).molecule (retainedCanonicalDeletion first).deletion line).symm)
      (fun line => (AllODeletion.physicalLabeledTarget_label_map
        (retainedCanonicalOneLayer second).molecule (retainedCanonicalDeletion second).deletion line).symm)).trans
      (retainedCanonicalTerminalPhysicalIso second))

/-- The induced terminal isomorphism preserves every retained raw edge's
complete-deletion ancestry. -/
theorem retainedBasePhysicalIso_edge
    (edge : (retainedCanonicalOneLayer first).molecule.data.incidence.Edge) :
    (retainedBasePhysicalIso iso).dataIso.incidenceIso.edgeEquiv
      ((retainedCanonicalTerminalPhysicalIso first).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (retainedCanonicalDeletion first).deletion edge)) =
      (retainedCanonicalTerminalPhysicalIso second).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (retainedCanonicalDeletion second).deletion
          (iso.dataIso.incidenceIso.edgeEquiv edge)) := by
  change (retainedCanonicalTerminalPhysicalIso second).dataIso.incidenceIso.edgeEquiv
    ((retainedPhysicalNormalForm iso).targetIso.incidenceIso.edgeEquiv
      ((retainedCanonicalTerminalPhysicalIso first).dataIso.incidenceIso.edgeEquiv.symm
        ((retainedCanonicalTerminalPhysicalIso first).dataIso.incidenceIso.edgeEquiv _))) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg (retainedCanonicalTerminalPhysicalIso second).dataIso.incidenceIso.edgeEquiv
    (Boltzmann.HardSphere.AllODeletionIsoNormalFormWitness.edgeMap_natural
      iso.dataIso (retainedCanonicalDeletion first).deletion (retainedCanonicalDeletion second).deletion
      (retainedPhysicalNormalForm iso) edge)

/-- Each independently computed terminal O pair transports through the
same physical normal form. -/
theorem retainedCanonicalTerminalOAtomPair_physical
    (atom : Definition57LayerOAtom (retainedCanonicalOneLayer first)) :
    Sym2.map (retainedBasePhysicalIso iso).dataIso.incidenceIso.edgeEquiv
        (retainedCanonicalTerminalOAtomPair first atom) =
      retainedCanonicalTerminalOAtomPair second
        (definition57ExactLayerOAtomEquiv (source := retainedCanonicalOneLayer first)
          (target := retainedCanonicalOneLayer second) iso.dataIso.incidenceIso atom) := by
  unfold retainedCanonicalTerminalOAtomPair
  rw [Sym2.map_map]
  have maps :
      (fun edge => (retainedBasePhysicalIso iso).dataIso.incidenceIso.edgeEquiv
        ((retainedCanonicalTerminalPhysicalIso first).dataIso.incidenceIso.edgeEquiv
          (definition57AllODeletionEdgeMap (retainedCanonicalDeletion first).deletion edge))) =
      (fun edge => (retainedCanonicalTerminalPhysicalIso second).dataIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap (retainedCanonicalDeletion second).deletion
          (iso.dataIso.incidenceIso.edgeEquiv edge))) := by
    funext edge
    exact retainedBasePhysicalIso_edge iso edge
  change Sym2.map (fun edge => (retainedBasePhysicalIso iso).dataIso.incidenceIso.edgeEquiv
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
theorem retainedPhysicalSelectionForest_physical_map
    (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
      parameters.Lambda first.source.2.1.1)
    (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) s_le_N).AllRootComponentsSmall
      parameters.Lambda second.source.2.1.1) :
    (retainedPhysicalSelectionForest first firstSmall).1.map
        (physicalLabeledOverlapEquiv (retainedBasePhysicalIso iso)).toEmbedding =
      (retainedPhysicalSelectionForest second secondSmall).1 := by
  apply Finset.ext
  intro overlap
  obtain ⟨original, rfl⟩ := (physicalLabeledOverlapEquiv (retainedBasePhysicalIso iso)).surjective overlap
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply,
    retainedPhysicalSelectionForest_mem_iff_ownOAtom first firstSmall,
    retainedPhysicalSelectionForest_mem_iff_ownOAtom second secondSmall]
  let atoms := definition57ExactLayerOAtomEquiv (source := retainedCanonicalOneLayer first)
    (target := retainedCanonicalOneLayer second) iso.dataIso.incidenceIso
  constructor
  · rintro ⟨atom, pair⟩
    refine ⟨atoms atom, ?_⟩
    rw [← retainedCanonicalTerminalOAtomPair_physical iso atom, pair, Sym2.map_mk]
    rfl
  · rintro ⟨atom, pair⟩
    obtain ⟨originalAtom, rfl⟩ := atoms.surjective atom
    refine ⟨originalAtom, ?_⟩
    apply Sym2.map.injective (retainedBasePhysicalIso iso).dataIso.incidenceIso.edgeEquiv.injective
    rw [retainedCanonicalTerminalOAtomPair_physical iso originalAtom, Sym2.map_mk]
    exact pair

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
