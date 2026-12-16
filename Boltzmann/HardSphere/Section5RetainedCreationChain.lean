module

public import Boltzmann.HardSphere.Section5RetainedIntrinsicForest
public import Boltzmann.HardSphere.Section5CreationChainBaseTransport
public import Boltzmann.HardSphere.Section5CreationChainEdgePairReadback

/-!
# A genuine creation chain for the actual retained molecule

Reverse its already constructed complete deletion, then transport the
terminal to the proved retained C-base. Every creation pair is one of the
retained molecule's own O pairs, exactly once. This supplies the actual
left chain used when replacing the discarded complement in (5.30).
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- Distinct retained O atoms give distinct original terminal pairs. -/
theorem retainedCanonicalTerminalOAtomPair_injective :
    Function.Injective (retainedCanonicalTerminalOAtomPair split) := by
  intro first second equal
  have original := congrArg
    (Sym2.map (fun edge => ((retainedBaseRestriction split).edgeEquiv.symm edge).1)) equal
  rw [retainedCanonicalTerminalOAtomPair_source, retainedCanonicalTerminalOAtomPair_source] at original
  apply (retainedCanonicalOAtomOverlapEquiv split).injective
  exact Subtype.ext (definition510PossibleOverlap_edgePair_injective (retainedBaseOriginal split) original)

/-- The actual retained molecule has a creation chain from its retained
C-base, with its precise own-O pair list and no repeated pair. The complete
target is retained up to an all-label-preserving physical isomorphism. -/
theorem exists_retainedBase_creationChain :
    ∃ (target : LabeledMolecule)
      (iso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer split).molecule target)
      (chain : LabeledOCreationChain (retainedPhysicalBase split) target),
      (∀ edge, chain.edgeToStart (iso.dataIso.incidenceIso.edgeEquiv edge) =
        (retainedCanonicalTerminalPhysicalIso split).dataIso.incidenceIso.edgeEquiv
          (definition57AllODeletionEdgeMap (retainedCanonicalDeletion split).deletion edge)) ∧
      chain.originalEdgePairs.Nodup ∧
      (∀ pair, pair ∈ chain.originalEdgePairs ↔
        ∃ atom : Definition57LayerOAtom (retainedCanonicalOneLayer split),
          retainedCanonicalTerminalOAtomPair split atom = pair) := by
  let M := retainedCanonicalOneLayer split
  let deletion := (retainedCanonicalDeletion split).deletion
  let terminal := deletion.physicalLabeledTarget M.molecule
  let chain := Boltzmann.HardSphere.AllODeletion.reverseLabeledCreationChain deletion terminal.labels
  let read := Sym2.map (retainedCanonicalTerminalPhysicalIso split).dataIso.incidenceIso.edgeEquiv
  have edges : chain.edgeToStart = definition57AllODeletionEdgeMap deletion := by
    have result := chain.allODeletionEdgeMap_eq_edgeToStart deletion.target_isCMolecule
    rw [Boltzmann.HardSphere.AllODeletion.reverseLabeledCreationChain_toAllODeletion] at result
    exact result.symm
  have finalRead (atom : M.molecule.data.incidence.OAtom) :
      read (chain.finalOAtomPair atom) =
        retainedCanonicalTerminalOAtomPair split (M.oAtomEquiv atom) := by
    change Sym2.map _ (Sym2.map chain.edgeToStart _) = _
    rw [edges, Sym2.map_map]
    rfl
  have distinct : Function.Injective (read ∘ chain.finalOAtomPair) := by
    intro first second same
    change read (chain.finalOAtomPair first) = read (chain.finalOAtomPair second) at same
    rw [finalRead, finalRead] at same
    exact M.oAtomEquiv.injective ((retainedCanonicalTerminalOAtomPair_injective split) same)
  have nodup := chain.mapped_originalEdgePairs_nodup deletion.target_isCMolecule read distinct
  have pairs (pair : Sym2 (retainedPhysicalBase split).data.incidence.Edge) :
      pair ∈ chain.originalEdgePairs.map read ↔
        ∃ atom : Definition57LayerOAtom M, retainedCanonicalTerminalOAtomPair split atom = pair := by
    constructor
    · intro member
      obtain ⟨oldPair, oldMember, readEq⟩ := List.mem_map.mp member
      obtain ⟨atom, atomEq⟩ := (chain.mem_originalEdgePairs_iff_finalOAtom
        deletion.target_isCMolecule oldPair).mp oldMember
      exact ⟨M.oAtomEquiv atom, (finalRead atom).symm.trans ((congrArg read atomEq).trans readEq)⟩
    · rintro ⟨atom, atomEq⟩
      let rawAtom := M.oAtomEquiv.symm atom
      apply List.mem_map.mpr
      refine ⟨chain.finalOAtomPair rawAtom,
        (chain.mem_originalEdgePairs_iff_finalOAtom deletion.target_isCMolecule _).mpr ⟨rawAtom, rfl⟩, ?_⟩
      rw [finalRead, Equiv.apply_symm_apply]
      exact atomEq
  obtain ⟨target, targetIso, transported, edgeSquare, pairSquare⟩ :=
    chain.exists_transportBaseIso (retainedCanonicalTerminalPhysicalIso split)
  let originalIso : PhysicalLabeledMoleculeIso M.molecule
      (Boltzmann.HardSphere.AllODeletion.pullbackLabeledSource deletion terminal.labels) := {
    dataIso := MoleculeDataIso.refl _
    label_map := fun line => by
      change M.molecule.labels (deletion.lineEquiv.symm (deletion.lineEquiv line)) = _
      rw [Equiv.symm_apply_apply] }
  refine ⟨target, originalIso.trans targetIso, transported, ?_, ?_, ?_⟩
  · intro edge
    exact (edgeSquare edge).trans (congrArg
      (retainedCanonicalTerminalPhysicalIso split).dataIso.incidenceIso.edgeEquiv (congrFun edges edge))
  · rw [pairSquare]
    exact nodup
  · intro pair
    rw [pairSquare]
    exact pairs pair

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
