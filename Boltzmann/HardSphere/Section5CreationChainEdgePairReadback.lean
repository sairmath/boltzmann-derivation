module

public import Boltzmann.HardSphere.Section5OriginalCreationTraceConstruction
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ProvedExtensionalBijection

/-!
# Actual creation pairs read from final O atoms

The original replacement-pair list is recovered from final O atoms through
the chain's existing edge map. The established one-step retained and new
atom readers supply exact coverage and exclude repetitions whenever the
final mapped pairs are distinct. No tagged trace is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.LabeledOCreationChain
open Classical Boltzmann.Molecule
noncomputable section

/-- Original edge-pair reading of one final O atom, through the SAME chain. -/
def finalOAtomPair {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) (atom : target.data.incidence.OAtom) :
    Sym2 start.data.incidence.Edge :=
  Sym2.map chain.edgeToStart
    (definition510OAtomBottomEdgePair target.data.incidence target.wellFormed.atomsHaveTwoBottomPorts atom)

private theorem finalOAtomPair_retained
    {start current target : LabeledMolecule} (prior : LabeledOCreationChain start current)
    (created : LabeledOCreation current target) (atom : current.data.incidence.OAtom) :
    (prior.snoc created).finalOAtomPair (created.creation.optionToOAtom (some atom)) =
      prior.finalOAtomPair atom := by
  change Sym2.map (prior.edgeToStart ∘ created.creation.edgeMap) _ = _
  rw [← Sym2.map_map, Boltzmann.HardSphere.OCreation.map_oAtomBottomEdgePair_retainedOAtom created.creation]
  rfl

private theorem finalOAtomPair_inserted
    {start current target : LabeledMolecule} (prior : LabeledOCreationChain start current)
    (created : LabeledOCreation current target) :
    (prior.snoc created).finalOAtomPair created.creation.insertedOAtom =
      Sym2.mk (prior.edgeToStart created.creation.firstReplacement)
        (prior.edgeToStart created.creation.secondReplacement) := by
  change Sym2.map (prior.edgeToStart ∘ created.creation.edgeMap) _ = _
  rw [← Sym2.map_map, Boltzmann.HardSphere.OCreation.map_oAtomBottomEdgePair_insertedOAtom created.creation]
  rfl

/-- For a C-only start, the actual creation list covers exactly the final
O-atom readings. Repeated pairs are retained in this coverage statement. -/
theorem mem_originalEdgePairs_iff_finalOAtom
    {start target : LabeledMolecule} (chain : LabeledOCreationChain start target)
    (onlyC : start.data.IsCMolecule) (pair : Sym2 start.data.incidence.Edge) :
    pair ∈ chain.originalEdgePairs ↔ ∃ atom, chain.finalOAtomPair atom = pair := by
  induction chain with
  | nil =>
      constructor
      · intro member; exact False.elim (List.not_mem_nil member)
      · rintro ⟨atom, _⟩
        have impossible := atom.2
        rw [onlyC atom.1] at impossible
        cases impossible
  | snoc prior created ih =>
      rw [originalEdgePairs, List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨atom, equal⟩ | equal)
        · exact ⟨created.creation.optionToOAtom (some atom),
            (finalOAtomPair_retained prior created atom).trans equal⟩
        · exact ⟨created.creation.insertedOAtom, (finalOAtomPair_inserted prior created).trans equal.symm⟩
      · rintro ⟨atom, equal⟩
        obtain ⟨origin, rfl⟩ := created.creation.oAtomEquivOption.symm.surjective atom
        cases origin with
        | none => exact Or.inr ((finalOAtomPair_inserted prior created).symm.trans equal).symm
        | some previous =>
            exact Or.inl ⟨previous, (finalOAtomPair_retained prior created previous).symm.trans equal⟩

/-- Injectivity of the actual final edge-pair reader excludes repeated
creation pairs, including the newly inserted pair at each actual step. -/
theorem mapped_originalEdgePairs_nodup
    {start target : LabeledMolecule} {α : Type*}
    (chain : LabeledOCreationChain start target) (onlyC : start.data.IsCMolecule)
    (read : Sym2 start.data.incidence.Edge → α)
    (distinct : Function.Injective (read ∘ chain.finalOAtomPair)) :
    (chain.originalEdgePairs.map read).Nodup := by
  induction chain with
  | nil => exact List.nodup_nil
  | snoc prior created ih =>
      have previousDistinct : Function.Injective (read ∘ prior.finalOAtomPair) := by
        intro first second same
        have finalSame : (read ∘ (prior.snoc created).finalOAtomPair)
            (created.creation.optionToOAtom (some first)) =
            (read ∘ (prior.snoc created).finalOAtomPair)
              (created.creation.optionToOAtom (some second)) := by
          simpa only [Function.comp_apply, finalOAtomPair_retained] using same
        have atomSame := distinct finalSame
        have optionSame := congrArg created.creation.oAtomEquivOption atomSame
        change created.creation.oAtomEquivOption (created.creation.oAtomEquivOption.symm (some first)) =
          created.creation.oAtomEquivOption (created.creation.oAtomEquivOption.symm (some second)) at optionSame
        simpa only [Equiv.apply_symm_apply, Option.some.injEq] using optionSame
      rw [originalEdgePairs, List.map_append, List.map_cons, List.map_nil, List.nodup_append]
      refine ⟨ih previousDistinct, List.nodup_singleton _, ?_⟩
      intro previous previousMember next nextMember
      have nextEq := List.mem_singleton.mp nextMember
      subst next
      intro equal
      obtain ⟨pair, member, readEq⟩ := List.mem_map.mp previousMember
      obtain ⟨atom, pairEq⟩ := (mem_originalEdgePairs_iff_finalOAtom prior onlyC pair).mp member
      have finalSame : (read ∘ (prior.snoc created).finalOAtomPair)
          (created.creation.optionToOAtom (some atom)) =
          (read ∘ (prior.snoc created).finalOAtomPair) created.creation.insertedOAtom := by
        simp only [Function.comp_apply, finalOAtomPair_retained, finalOAtomPair_inserted]
        exact (congrArg read pairEq).trans (readEq.trans equal)
      have atomSame := distinct finalSame
      have impossible := congrArg created.creation.oAtomEquivOption atomSame
      change created.creation.oAtomEquivOption (created.creation.oAtomEquivOption.symm (some atom)) =
        created.creation.oAtomEquivOption created.creation.insertedOAtom at impossible
      simp only [Equiv.apply_symm_apply, OCreation.oAtomEquivOption_insertedOAtom] at impossible
      cases impossible

end
end Boltzmann.HardSphere.LabeledOCreationChain
