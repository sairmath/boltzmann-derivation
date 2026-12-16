module

public import Boltzmann.HardSphere.Section5RetainedCreationChain
public import Boltzmann.HardSphere.PhysicalRestrictionExtendedForest

/-!
# The retained creation chain realizes its actual regular local forest

Every retained O atom decodes to an actual local possible overlap. Its
pair is the original deletion pair, and its membership is the already
proved intrinsic forest test. Thus the genuine chain has exactly the
constructed local selection forest, with the original regular capacity.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- Every selected original pair has both endpoints in the retained region. -/
private theorem retainedOriginalOverlap_internal (overlap : split.source.2.1.1) :
    ∀ component ∈ (definition510PossibleOverlapGraph (retainedBaseOriginal split)).endpoints overlap.1,
      component ∈ retainedBaseRegion split := by
  have endpoints := (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N
    ).selectionForest_edge_endpoints_mem_rootedComponentUnion parameters.Lambda
      (definition510PossibleOverlapSet (retainedBaseOriginal split)) split.source.2.1 overlap.2
      (first := (retainedBaseOriginal split).1.data.incidence.moleculeComponentOfEdge overlap.1.firstEdge)
      (second := (retainedBaseOriginal split).1.data.incidence.moleculeComponentOfEdge overlap.1.secondEdge) rfl
  intro component member
  rcases Sym2.mem_iff.mp member with rfl | rfl
  · exact endpoints.1
  · exact endpoints.2

/-- The original tag supplies the actual local possible overlap of an O atom. -/
def retainedCanonicalOAtomLocalOverlap
    (atom : Definition57LayerOAtom (retainedCanonicalOneLayer split)) :
    Definition510LabeledPossibleOverlap (retainedPhysicalBase split) :=
  (definition510RestrictionPossibleOverlapEquivInduced
    (retainedBaseRestriction split) (retainedBase_labels split)).symm
    ⟨(retainedCanonicalOAtomOverlapEquiv split atom).1,
      retainedOriginalOverlap_internal split (retainedCanonicalOAtomOverlapEquiv split atom)⟩

/-- Its literal original edge identity is the old trace's selected tag. -/
theorem retainedCanonicalOAtomLocalOverlap_source
    (atom : Definition57LayerOAtom (retainedCanonicalOneLayer split)) :
    retainedPhysicalPairEmbedding split (retainedCanonicalOAtomLocalOverlap split atom) =
      (retainedCanonicalOAtomOverlapEquiv split atom).1 :=
  congrArg Subtype.val ((definition510RestrictionPossibleOverlapEquivInduced
    (base := retainedBaseOriginal split) (target := retainedPhysicalBase split)
    (selected := retainedBaseRegion split)
    (retainedBaseRestriction split) (retainedBase_labels split)).apply_symm_apply _)

/-- The decoded local pair is exactly the O atom's own complete-deletion pair. -/
theorem retainedCanonicalOAtomLocalOverlap_pair
    (atom : Definition57LayerOAtom (retainedCanonicalOneLayer split)) :
    retainedCanonicalTerminalOAtomPair split atom =
      Sym2.mk (retainedCanonicalOAtomLocalOverlap split atom).1.1.1
        (retainedCanonicalOAtomLocalOverlap split atom).1.1.2 := by
  apply Sym2.map.injective
    (f := fun edge => ((retainedBaseRestriction split).edgeEquiv.symm edge).1)
    (Subtype.val_injective.comp (retainedBaseRestriction split).edgeEquiv.symm.injective)
  rw [retainedCanonicalTerminalOAtomPair_source, Sym2.map_mk]
  exact congrArg (fun overlap : Definition510PossibleOverlap (retainedBaseOriginal split) =>
    Sym2.mk overlap.firstEdge overlap.secondEdge) (retainedCanonicalOAtomLocalOverlap_source split atom).symm

variable (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N
  ).AllRootComponentsSmall parameters.Lambda split.source.2.1.1)

/-- The actual local forest retains the same strict regular capacity. -/
theorem retainedPhysicalSelectionForest_regular :
    letI : Fintype (retainedPhysicalBase split).data.incidence.MoleculeComponent := Fintype.ofFinite _
    letI : Fintype (Definition510LabeledPossibleOverlap (retainedPhysicalBase split)) := Fintype.ofFinite _
    letI : Fintype (Definition510ExternalRootLine (retainedPhysicalBase split) s) := Fintype.ofFinite _
    letI := definition510LabeledPossibleOverlapLinearOrder (retainedPhysicalBase split)
    letI := definition510ExternalRootLineLinearOrder (retainedPhysicalBase split) s
    (definition510LabeledRootedTruncatedPenroseData (retainedPhysicalBase split) s).AllRootComponentsSmall
      parameters.Lambda (retainedPhysicalSelectionForest split small).1 := by
  letI : Fintype (retainedPhysicalBase split).data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap (retainedPhysicalBase split)) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine (retainedPhysicalBase split) s) := Fintype.ofFinite _
  letI : DecidableEq (retainedPhysicalBase split).data.incidence.MoleculeComponent := Classical.decEq _
  letI := definition510LabeledPossibleOverlapLinearOrder (retainedPhysicalBase split)
  letI := definition510ExternalRootLineLinearOrder (retainedPhysicalBase split) s
  let original := definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N
  let iso := definition510RestrictionPhysicalCarrierIso
    (base := retainedBaseOriginal split) (target := retainedPhysicalBase split)
    (selected := retainedBaseRegion split)
    (retainedBaseRestriction split) (retainedBase_labels split) s_le_N
  have closed : ∀ {first second}, first ∈ retainedBaseRegion split →
      original.SameComponentAt split.source.2.1.1 first second → second ∈ retainedBaseRegion split := by
    intro first second member connected
    obtain ⟨root, member⟩ := (original.mem_rootedComponentUnion_iff _ first).mp member
    exact (original.mem_rootedComponentUnion_iff _ second).mpr
      ⟨root, original.rootComponentVertices_closed _ root member connected⟩
  have inducedSmall := original.allRootComponentsSmall_inducedOn
    (retainedBaseRegion split) split.source.2.1.1 closed small
  apply (iso.allRootComponentsSmall_iff parameters.Lambda _).mp
  unfold retainedPhysicalSelectionForest
  rw [definition510RestrictionPhysicalInducedSelectionForest_map_val]
  exact inducedSmall

/-- The genuine retained creation chain has exactly the local regular
selection forest as its pair list, without repetitions or extra tags. -/
theorem exists_retainedSelected_creationChain :
    ∃ (target : LabeledMolecule)
      (_iso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer split).molecule target)
      (chain : LabeledOCreationChain (retainedPhysicalBase split) target),
      chain.originalEdgePairs.Nodup ∧
      (∀ pair, pair ∈ chain.originalEdgePairs ↔
        ∃ overlap ∈ (retainedPhysicalSelectionForest split small).1,
          Sym2.mk overlap.1.1.1 overlap.1.1.2 = pair) := by
  obtain ⟨target, iso, chain, _, nodup, pairs⟩ := exists_retainedBase_creationChain split
  refine ⟨target, iso, chain, nodup, ?_⟩
  intro pair
  rw [pairs]
  constructor
  · rintro ⟨atom, atomPair⟩
    refine ⟨retainedCanonicalOAtomLocalOverlap split atom, ?_,
      (retainedCanonicalOAtomLocalOverlap_pair split atom).symm.trans atomPair⟩
    rw [retainedPhysicalSelectionForest_mem_iff_source, retainedCanonicalOAtomLocalOverlap_source]
    exact (retainedCanonicalOAtomOverlapEquiv split atom).2
  · rintro ⟨overlap, member, pairEq⟩
    obtain ⟨atom, atomPair⟩ := (retainedPhysicalSelectionForest_mem_iff_ownOAtom split small overlap).mp member
    exact ⟨atom, atomPair.trans pairEq⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
