module

public import Boltzmann.HardSphere.Section5MarkedActualTerminal
public import Boltzmann.HardSphere.Section5RetainedIntrinsicForest

/-!
# The actual marked forest is read from the same component's own O atoms

Use the already proved marked terminal map and its literal raw-edge reader.
The independently constructed physical forest is identified with the actual
marked component's own complete-deletion pairs. This is the intrinsic
AL-prime identification required by the original local marked operator.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction Boltzmann.Combinatorics
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev canonical := canonicalSourceSplit split
private abbrev retained := (canonical split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) Hprev)
private abbrev localM (part : Part split small Hprev) :=
  definition514ActualComponentOneLayerMolecule (retained split small) Hprev part
private abbrev flatM (part : Part split small Hprev) :=
  restrictedActualOneLayer (sourceOriginalOneLayer split) (markedActualOriginalComponents split small Hprev part)
private abbrev flatRestriction (part : Part split small Hprev) :=
  canonicalComponentRestrictionRealization (sourceOriginalOneLayer split).molecule.wellFormed
    (markedActualOriginalComponents split small Hprev part)
private abbrev baseRestriction (part : Part split small Hprev) :=
  canonicalComponentRestrictionRealization (definition510BaseLabeledMolecule (retainedBaseOriginal split)).wellFormed
    (markedActualBaseRegion (canonical split) small Hprev part)

private def sourceAtoms (part : Part split small Hprev) :
    Definition57LayerOAtom (localM split small Hprev part) ≃
      ComponentRestrictionOAtom (sourceOriginalOneLayer split).molecule.data
        (markedActualOriginalComponents split small Hprev part) :=
  (localM split small Hprev part).oAtomEquiv.symm.trans
    ((markedActualFlattenPhysicalIso split small Hprev roots part).dataIso.incidenceIso.oAtomEquiv.trans
      (flatRestriction split small Hprev part).oAtomEquivSelectedSource)

/-- Read an actual marked O atom through its own constructed deletion and
the same physical terminal map used for its AL-prime C-base. -/
def markedActualTerminalOAtomPair (part : Part split small Hprev)
    (atom : Definition57LayerOAtom (localM split small Hprev part)) :
    Sym2 (markedActualCBase (canonical split) small Hprev part).data.incidence.Edge :=
  Sym2.map (fun edge => (markedActualTerminalPhysicalIso split small Hprev roots part).dataIso.incidenceIso.edgeEquiv
    (definition57AllODeletionEdgeMap (markedActualDeletion split small Hprev roots part).deletion edge))
    (definition510OAtomBottomEdgePair (localM split small Hprev part).molecule.data.incidence
      (localM split small Hprev part).molecule.wellFormed.atomsHaveTwoBottomPorts atom.1)

private theorem terminalPair_source (part : Part split small Hprev)
    (atom : Definition57LayerOAtom (localM split small Hprev part)) :
    Sym2.map (fun edge => ((baseRestriction split small Hprev part).edgeEquiv.symm edge).1)
        (markedActualTerminalOAtomPair split small Hprev roots part atom) =
      Sym2.mk (split.trace.canonicalTargetOAtomEquivSet (sourceAtoms split small Hprev roots part atom).1).1.firstEdge
        (split.trace.canonicalTargetOAtomEquivSet (sourceAtoms split small Hprev roots part atom).1).1.secondEdge := by
  let flattened := (markedActualFlattenPhysicalIso split small Hprev roots part).dataIso.incidenceIso
  let restriction := flatRestriction split small Hprev part
  unfold markedActualTerminalOAtomPair
  erw [Sym2.map_map]
  have maps :
      (fun edge => ((baseRestriction split small Hprev part).edgeEquiv.symm
        ((markedActualTerminalPhysicalIso split small Hprev roots part).dataIso.incidenceIso.edgeEquiv
          (definition57AllODeletionEdgeMap (markedActualDeletion split small Hprev roots part).deletion edge))).1) =
      (fun edge => split.trace.edgeToBase (restriction.edgeEquiv.symm (flattened.edgeEquiv edge)).1) := by
    funext edge
    have same := markedActualTerminalPhysicalIso_edge split small Hprev roots part edge
    have original := split.trace.chain.allODeletionEdgeMap_eq_edgeToStart (retainedBaseOriginal split).1.isCMolecule
    exact same.trans (congrFun original _)
  change Sym2.map (fun edge => ((baseRestriction split small Hprev part).edgeEquiv.symm
    ((markedActualTerminalPhysicalIso split small Hprev roots part).dataIso.incidenceIso.edgeEquiv
      (definition57AllODeletionEdgeMap (markedActualDeletion split small Hprev roots part).deletion edge))).1) _ = _
  erw [maps]
  change Sym2.map (split.trace.edgeToBase ∘ (fun edge => (restriction.edgeEquiv.symm edge).1) ∘ flattened.edgeEquiv) _ = _
  erw [← Sym2.map_map (g := split.trace.edgeToBase)
    (f := (fun edge => (restriction.edgeEquiv.symm edge).1) ∘ flattened.edgeEquiv)]
  erw [← Sym2.map_map (g := fun edge => (restriction.edgeEquiv.symm edge).1)
    (f := flattened.edgeEquiv)]
  erw [Boltzmann.HardSphere.RawIncidenceIso.oAtomBottomEdgePair_map flattened
    (localM split small Hprev part).molecule.wellFormed.atomsHaveTwoBottomPorts atom.1]
  erw [restrictedOAtomBottomEdgePair_map (source := sourceOriginalOneLayer split)
    (target := flatM split small Hprev part) restriction (flattened.oAtomEquiv atom.1)]
  exact split.trace.canonicalTargetOAtomEquivSet_bottomEdgePair_map
    (sourceAtoms split small Hprev roots part atom).1

/-- The independently induced forest reads the literal original selected
edge through the complete physical possible-pair embedding. -/
theorem markedActualSelectionForest_mem_iff_source (part : Part split small Hprev)
    (overlap : Definition510LabeledPossibleOverlap (markedActualCBase (canonical split) small Hprev part)) :
    overlap ∈ (markedActualSelectionForest (canonical split) small Hprev part).1 ↔
      restrictedCBasePairEmbedding (retainedBaseOriginal split)
        (markedActualBaseRegion (canonical split) small Hprev part) overlap ∈ split.source.2.1.1 := by
  letI : Fintype (markedActualCBase (canonical split) small Hprev part).data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap (markedActualCBase (canonical split) small Hprev part)) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine (markedActualCBase (canonical split) small Hprev part) s) := Fintype.ofFinite _
  letI := definition510LabeledPossibleOverlapLinearOrder (markedActualCBase (canonical split) small Hprev part)
  letI := definition510ExternalRootLineLinearOrder (markedActualCBase (canonical split) small Hprev part) s
  unfold markedActualSelectionForest
  rw [definition510RestrictionPhysicalInducedSelectionForest_val,
    RootedTruncatedPenroseData.CarrierIso.mem_unmapEdges_iff,
    RootedTruncatedPenroseData.mem_inducedEdges_iff]
  rfl

private theorem sourceAtom_selected (part : Part split small Hprev)
    (overlap : Definition510LabeledPossibleOverlap (markedActualCBase (canonical split) small Hprev part))
    (atom : (sourceOriginalOneLayer split).molecule.data.incidence.OAtom)
    (tag : (split.trace.canonicalTargetOAtomEquivSet atom).1 =
      restrictedCBasePairEmbedding (retainedBaseOriginal split)
        (markedActualBaseRegion (canonical split) small Hprev part) overlap) :
    atom.1 ∈ (sourceOriginalOneLayer split).molecule.data.atomsInMoleculeComponents
      (markedActualOriginalComponents split small Hprev part) := by
  let ports := (sourceOriginalOneLayer split).molecule.data.incidence.bottomPortPair
    (sourceOriginalOneLayer split).molecule.wellFormed.atomsHaveTwoBottomPorts atom.1
  let edge := (sourceOriginalOneLayer split).molecule.data.incidence.portEdge ports.first
  let original := restrictedCBasePairEmbedding (retainedBaseOriginal split)
    (markedActualBaseRegion (canonical split) small Hprev part) overlap
  have pairMember : split.trace.edgeToBase edge ∈ Sym2.mk original.firstEdge original.secondEdge := by
    apply (congrArg (fun overlap : Definition510PossibleOverlap (retainedBaseOriginal split) =>
      split.trace.edgeToBase edge ∈ Sym2.mk overlap.firstEdge overlap.secondEdge) tag).mp
    erw [← split.trace.canonicalTargetOAtomEquivSet_bottomEdgePair_map atom]
    apply Sym2.mem_map.mpr
    refine ⟨edge, ?_, rfl⟩
    erw [definition510OAtomBottomEdgePair_eq_pair _ _ atom ports]
    exact Sym2.mem_mk_left _ _
  have terminalMember : (retainedBaseOriginal split).1.data.EdgeInMoleculeComponents
      (markedActualBaseRegion (canonical split) small Hprev part) (split.trace.edgeToBase edge) := by
    rcases Sym2.mem_iff.mp pairMember with same | same
    · rw [same]
      exact ((retainedBaseOriginal split).1.data.mem_edgesInMoleculeComponents_iff _ _).mp
        ((baseRestriction split small Hprev part).edgeEquiv.symm overlap.1.1.1).2
    · rw [same]
      exact ((retainedBaseOriginal split).1.data.mem_edgesInMoleculeComponents_iff _ _).mp
        ((baseRestriction split small Hprev part).edgeEquiv.symm overlap.1.1.2).2
  apply ((sourceOriginalOneLayer split).molecule.data.mem_atomsInMoleculeComponents_iff _ _).mpr
  refine ⟨edge, .bottom, ?_, RawIncidence.edgeAtAtomOnBottom_portEdge ports.first_mem⟩
  apply (split.trace.allODeletion.selectedComponentSet_edge_mem_iff
    (markedActualOriginalComponents split small Hprev part) edge).mp
  rw [markedActualTerminalComponentSet split small Hprev part]
  have edges := split.trace.chain.allODeletionEdgeMap_eq_edgeToStart (retainedBaseOriginal split).1.isCMolecule
  change (retainedBaseOriginal split).1.data.EdgeInMoleculeComponents
    (markedActualBaseRegion (canonical split) small Hprev part)
    (definition57AllODeletionEdgeMap split.trace.allODeletion edge)
  erw [congrFun edges edge]
  exact terminalMember

/-- Exactly the component's own O atoms supply its independently induced
forest, using the same terminal map and literal raw edge pairs throughout. -/
theorem markedActualSelectionForest_mem_iff_ownOAtom (part : Part split small Hprev)
    (overlap : Definition510LabeledPossibleOverlap (markedActualCBase (canonical split) small Hprev part)) :
    overlap ∈ (markedActualSelectionForest (canonical split) small Hprev part).1 ↔
      ∃ atom : Definition57LayerOAtom (localM split small Hprev part),
        markedActualTerminalOAtomPair split small Hprev roots part atom = Sym2.mk overlap.1.1.1 overlap.1.1.2 := by
  rw [markedActualSelectionForest_mem_iff_source split small Hprev part overlap]
  let decoded := restrictedCBasePairEmbedding (retainedBaseOriginal split)
    (markedActualBaseRegion (canonical split) small Hprev part) overlap
  constructor
  · intro member
    let original := split.trace.canonicalTargetOAtomEquivSet.symm ⟨decoded, member⟩
    have tag : (split.trace.canonicalTargetOAtomEquivSet original).1 = decoded :=
      congrArg Subtype.val (split.trace.canonicalTargetOAtomEquivSet.apply_symm_apply ⟨decoded, member⟩)
    let selected : ComponentRestrictionOAtom (sourceOriginalOneLayer split).molecule.data
        (markedActualOriginalComponents split small Hprev part) :=
      ⟨original, sourceAtom_selected split small Hprev part overlap original tag⟩
    let atom := (sourceAtoms split small Hprev roots part).symm selected
    refine ⟨atom, ?_⟩
    apply Sym2.map.injective
      (f := fun edge => ((baseRestriction split small Hprev part).edgeEquiv.symm edge).1)
      (Subtype.val_injective.comp (baseRestriction split small Hprev part).edgeEquiv.symm.injective)
    erw [terminalPair_source split small Hprev roots part atom, Sym2.map_mk]
    have same := congrArg (fun selected => (split.trace.canonicalTargetOAtomEquivSet selected.1).1)
      ((sourceAtoms split small Hprev roots part).apply_symm_apply selected)
    have tagged : (split.trace.canonicalTargetOAtomEquivSet (sourceAtoms split small Hprev roots part atom).1).1 = decoded :=
      same.trans tag
    rw [tagged]
    rfl
  · rintro ⟨atom, pair⟩
    have decodedPair := congrArg
      (Sym2.map (fun edge => ((baseRestriction split small Hprev part).edgeEquiv.symm edge).1)) pair
    erw [terminalPair_source split small Hprev roots part atom, Sym2.map_mk] at decodedPair
    have tag : (split.trace.canonicalTargetOAtomEquivSet (sourceAtoms split small Hprev roots part atom).1).1 = decoded :=
      definition510PossibleOverlap_edgePair_injective (retainedBaseOriginal split) decodedPair
    change decoded ∈ split.source.2.1.1
    exact tag ▸ (split.trace.canonicalTargetOAtomEquivSet (sourceAtoms split small Hprev roots part atom).1).2

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
