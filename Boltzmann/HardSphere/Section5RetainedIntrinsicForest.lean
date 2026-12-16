module

public import Boltzmann.HardSphere.Section5RetainedTerminalForest

/-!
# Exact intrinsic characterization of the retained selection forest

The previously constructed local forest consists precisely of the retained
molecule's own O-atom pairs after its complete deletion. The source forest
is used to prove this characterization, not as an additional intrinsic
membership condition.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- The retained O atoms exhaust the actual original selected overlaps. -/
def retainedCanonicalOAtomOverlapEquiv :
    Definition57LayerOAtom (retainedCanonicalOneLayer split) ≃ split.source.2.1.1 :=
  (retainedCanonicalOAtomEquiv split).trans
    ((sourceOriginalOneLayer split).oAtomEquiv.symm.trans split.trace.canonicalTargetOAtomEquivSet)

variable (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
  parameters.Lambda split.source.2.1.1)

/-- Membership in the constructed local forest reads original membership
through the complete possible-pair decoder. -/
theorem retainedPhysicalSelectionForest_mem_iff_source
    (overlap : Definition510LabeledPossibleOverlap (retainedPhysicalBase split)) :
    overlap ∈ (retainedPhysicalSelectionForest split small).1 ↔
      retainedPhysicalPairEmbedding split overlap ∈ split.source.2.1.1 := by
  letI : Fintype (retainedPhysicalBase split).data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap (retainedPhysicalBase split)) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine (retainedPhysicalBase split) s) := Fintype.ofFinite _
  letI := definition510LabeledPossibleOverlapLinearOrder (retainedPhysicalBase split)
  letI := definition510ExternalRootLineLinearOrder (retainedPhysicalBase split) s
  unfold retainedPhysicalSelectionForest
  rw [definition510RestrictionPhysicalInducedSelectionForest_val,
    RootedTruncatedPenroseData.CarrierIso.mem_unmapEdges_iff,
    RootedTruncatedPenroseData.mem_inducedEdges_iff]
  rfl

/-- No discarded presentation enters the membership test: an edge belongs
exactly when it is the image of one of the retained molecule's own O pairs. -/
theorem retainedPhysicalSelectionForest_mem_iff_ownOAtom
    (overlap : Definition510LabeledPossibleOverlap (retainedPhysicalBase split)) :
    overlap ∈ (retainedPhysicalSelectionForest split small).1 ↔
      ∃ atom : Definition57LayerOAtom (retainedCanonicalOneLayer split),
        retainedCanonicalTerminalOAtomPair split atom = Sym2.mk overlap.1.1.1 overlap.1.1.2 := by
  rw [retainedPhysicalSelectionForest_mem_iff_source split small overlap]
  constructor
  · intro member
    obtain ⟨atom, tag⟩ := (retainedCanonicalOAtomOverlapEquiv split).surjective
      ⟨retainedPhysicalPairEmbedding split overlap, member⟩
    refine ⟨atom, ?_⟩
    apply Sym2.map.injective
      (f := fun edge => ((retainedBaseRestriction split).edgeEquiv.symm edge).1)
      (Subtype.val_injective.comp (retainedBaseRestriction split).edgeEquiv.symm.injective)
    rw [retainedCanonicalTerminalOAtomPair_source, Sym2.map_mk]
    have tagged := congrArg Subtype.val tag
    change (split.trace.canonicalTargetOAtomEquivSet (retainedCanonicalOAtomEquiv split atom).1).1 =
      retainedPhysicalPairEmbedding split overlap at tagged
    rw [tagged]
    rfl
  · rintro ⟨atom, pair⟩
    have decoded := congrArg
      (Sym2.map (fun edge => ((retainedBaseRestriction split).edgeEquiv.symm edge).1)) pair
    rw [retainedCanonicalTerminalOAtomPair_source, Sym2.map_mk] at decoded
    have tagged :
        (split.trace.canonicalTargetOAtomEquivSet (retainedCanonicalOAtomEquiv split atom).1).1 =
          retainedPhysicalPairEmbedding split overlap :=
      definition510PossibleOverlap_edgePair_injective (retainedBaseOriginal split) decoded
    exact tagged ▸ (split.trace.canonicalTargetOAtomEquivSet (retainedCanonicalOAtomEquiv split atom).1).2

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
