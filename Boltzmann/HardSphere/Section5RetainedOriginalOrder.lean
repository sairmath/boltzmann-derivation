module

public import Boltzmann.HardSphere.Section5OriginalSourceOrderFactor
public import Boltzmann.HardSphere.ComponentRestrictionJoinedPairEmbedding
public import Boltzmann.Molecule.ComponentRestrictionPrecedes

/-!
# Original O order on the actual retained molecule

Whole-component restriction preserves and reflects original maximal
ov-segments and the original nonempty parent order. All O-atoms of an
actual Penrose source lie in its retained component union. Consequently
its complete ordered-contact condition is precisely the condition on the
actual retained O-atom carrier, with the same clocks and selected edges.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem share_iff_edges (M : RawIncidence) (first second : M.Atom) :
    (∃ segment : M.MaximalOvSegment, segment.IncidentAt first ∧ segment.IncidentAt second) ↔
      ∃ firstEdge secondEdge : M.Edge, ∃ firstSide secondSide : Side,
        M.SameMaximalOvSegment firstEdge secondEdge ∧
          M.EdgeAtAtomOnSide first firstSide firstEdge ∧
          M.EdgeAtAtomOnSide second secondSide secondEdge := by
  constructor
  · rintro ⟨segment, ⟨firstSide, firstEdge, firstMember, firstAt⟩,
      ⟨secondSide, secondEdge, secondMember, secondAt⟩⟩
    exact ⟨firstEdge, secondEdge, firstSide, secondSide,
      M.sameMaximalOvSegment_of_mem_maximalOvSegment segment firstMember secondMember, firstAt, secondAt⟩
  · rintro ⟨firstEdge, secondEdge, firstSide, secondSide, same, firstAt, secondAt⟩
    exact ⟨M.maximalOvSegmentOf firstEdge,
      ⟨firstSide, firstEdge, M.mem_maximalOvSegmentOf firstEdge, firstAt⟩,
      ⟨secondSide, secondEdge, (M.mem_maximalOvSegmentEdges firstEdge secondEdge).mpr same, secondAt⟩⟩

/-- The exact two-branch maximal-segment relation is preserved and
reflected by whole-component restriction, including either incident side. -/
theorem oAtomsShareMaximalOvSegment_restriction_iff
    {ell : ℕ} {source target : Definition57OneLayerMolecule ell}
    {components : Finset source.molecule.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source.molecule.data target.molecule.data components)
    (first second : Definition57LayerOAtom target) :
    Definition57OAtomsShareMaximalOvSegment target first second ↔
      Definition57OAtomsShareMaximalOvSegment source
        (definition57ExactLayerOAtomSelectedSource restriction first)
        (definition57ExactLayerOAtomSelectedSource restriction second) := by
  unfold Definition57OAtomsShareMaximalOvSegment
  rw [share_iff_edges, share_iff_edges]
  constructor
  · rintro ⟨firstEdge, secondEdge, firstSide, secondSide, same, firstAt, secondAt⟩
    refine ⟨(restriction.edgeEquiv.symm firstEdge).1, (restriction.edgeEquiv.symm secondEdge).1,
      firstSide, secondSide, restriction.sameMaximalOvSegment_reflect same, ?_, ?_⟩
    · apply (restriction.edgeAtAtomOnSide_iff (restriction.atomEquiv.symm first.1.1)
        firstSide (restriction.edgeEquiv.symm firstEdge)).mp
      simpa only [Equiv.apply_symm_apply] using firstAt
    · apply (restriction.edgeAtAtomOnSide_iff (restriction.atomEquiv.symm second.1.1)
        secondSide (restriction.edgeEquiv.symm secondEdge)).mp
      simpa only [Equiv.apply_symm_apply] using secondAt
  · rintro ⟨firstEdge, secondEdge, firstSide, secondSide, same, firstAt, secondAt⟩
    have firstMember := restriction.edge_mem_of_atom_mem (restriction.atomEquiv.symm first.1.1).2 firstAt
    have secondMember := restriction.edge_mem_of_atom_mem (restriction.atomEquiv.symm second.1.1).2 secondAt
    refine ⟨restriction.edgeEquiv ⟨firstEdge, firstMember⟩,
      restriction.edgeEquiv ⟨secondEdge, secondMember⟩, firstSide, secondSide,
      restriction.sameMaximalOvSegment_map firstMember secondMember same, ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using
        (restriction.edgeAtAtomOnSide_iff (restriction.atomEquiv.symm first.1.1)
          firstSide ⟨firstEdge, firstMember⟩).mpr firstAt
    · simpa only [Equiv.apply_symm_apply] using
        (restriction.edgeAtAtomOnSide_iff (restriction.atomEquiv.symm second.1.1)
          secondSide ⟨secondEdge, secondMember⟩).mpr secondAt

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- The actual retained molecule with its printed external roots, in
both branches of the original selection algorithm. -/
def retainedOriginalOneLayer : Definition57OneLayerMolecule ell where
  molecule := split.realization.retainedWithExternalRoots
  layer_positive := (definition510Equation525PhysicalCreatedTargetOneLayerMolecule
    (definition510Equation525PhysicalForget split.source)).layer_positive
  lowestLayer_eq := split.realization.retainedWithExternalRoots_isSingleLayerAt.1
  highestLayer_eq := split.realization.retainedWithExternalRoots_isSingleLayerAt.2

private def retainedRawOneLayer : Definition57OneLayerMolecule ell where
  molecule := split.realization.retained
  layer_positive := (definition510Equation525PhysicalCreatedTargetOneLayerMolecule
    (definition510Equation525PhysicalForget split.source)).layer_positive
  lowestLayer_eq := split.realization.retained_isSingleLayerAt.1
  highestLayer_eq := split.realization.retained_isSingleLayerAt.2

/-- All original O-atoms occur exactly once in the actual retained part. -/
def retainedOriginalOAtomEquiv :
    Definition57LayerOAtom (retainedOriginalOneLayer split) ≃
      Definition57LayerOAtom (definition510Equation525PhysicalCreatedTargetOneLayerMolecule
        (definition510Equation525PhysicalForget split.source)) :=
  (retainedOriginalOneLayer split).oAtomEquiv.symm.trans
    (split.realization.retainedOAtomEquivTargetOAtom.trans
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule
        (definition510Equation525PhysicalForget split.source)).oAtomEquiv)

/-- The full original `1_prec` is exactly its retained-molecule version;
no O relation or common maximal-segment condition disappears. -/
theorem retainedOriginal_overlapOrder_iff
    (times : Definition57LayerOAtom (definition510Equation525PhysicalCreatedTargetOneLayerMolecule
      (definition510Equation525PhysicalForget split.source)) → ℝ≥0) :
    Definition57OverlapOrderEvent (retainedOriginalOneLayer split)
        (times ∘ retainedOriginalOAtomEquiv split) ↔
      Definition57OverlapOrderEvent (definition510Equation525PhysicalCreatedTargetOneLayerMolecule
        (definition510Equation525PhysicalForget split.source)) times := by
  have shared (first second : Definition57LayerOAtom (retainedOriginalOneLayer split)) :
      Definition57OAtomsShareMaximalOvSegment (retainedOriginalOneLayer split) first second ↔
        Definition57OAtomsShareMaximalOvSegment
          (definition510Equation525PhysicalCreatedTargetOneLayerMolecule
            (definition510Equation525PhysicalForget split.source))
          (retainedOriginalOAtomEquiv split first) (retainedOriginalOAtomEquiv split second) :=
    oAtomsShareMaximalOvSegment_restriction_iff
      (source := definition510Equation525PhysicalCreatedTargetOneLayerMolecule
        (definition510Equation525PhysicalForget split.source))
      (target := retainedRawOneLayer split) split.realization.retainedRestriction first second
  have precedes (first second : Definition57LayerOAtom (retainedOriginalOneLayer split)) :
      (retainedOriginalOneLayer split).molecule.data.incidence.Precedes first.1.1 second.1.1 ↔
        split.source.2.2.1.data.incidence.Precedes
          (retainedOriginalOAtomEquiv split first).1.1 (retainedOriginalOAtomEquiv split second).1.1 :=
    split.realization.retainedRestriction.precedes_iff_source first.1.1 second.1.1
  constructor
  · intro ordered first second related sameSegment
    obtain ⟨localFirst, rfl⟩ := (retainedOriginalOAtomEquiv split).surjective first
    obtain ⟨localSecond, rfl⟩ := (retainedOriginalOAtomEquiv split).surjective second
    exact ordered localFirst localSecond ((precedes _ _).mpr related) ((shared _ _).mpr sameSegment)
  · intro ordered first second related sameSegment
    exact ordered _ _ ((precedes _ _).mp related) ((shared _ _).mp sameSegment)

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : ℝ≥0)

/-- The same genuine original selected contacts indexed by the ACTUAL
retained O-atoms and ordered by the retained molecule's own relations. -/
def retainedOriginalOrderedContactEvent (initial : Definition51FullConfiguration d N) : Prop :=
  ∃ times : Definition57LayerOAtom (retainedOriginalOneLayer split) → ℝ≥0,
    (∀ atom, let overlap := (split.realization.retainedOAtomEquivSelectionForestEdge atom.1).1
      ∃ context : EdgeContext hd positive parameters.Lambda parameters.Gamma tau
          (possibleOverlapMolecules (definition510Equation525PhysicalUnderlyingBase split.source.1) overlap) initial,
        EdgeInteraction context (componentEdge _ overlap.firstEdge) (componentEdge _ overlap.secondEdge) ∧
          EdgePrecollisionAt context (componentEdge _ overlap.firstEdge) (componentEdge _ overlap.secondEdge)
            (times atom)) ∧
    Definition57OverlapOrderEvent (retainedOriginalOneLayer split) times

/-- The actual source order event is exactly the actual retained order
event, including all original contacts and clocks, in both regimes. -/
theorem sourceOrderedContactEvent_iff_retainedOriginal
    (initial : Definition51FullConfiguration d N) :
    sourceOrderedContactEvent hd positive tau split initial ↔
      retainedOriginalOrderedContactEvent split hd positive tau initial := by
  constructor
  · rintro ⟨times, contacts, ordered⟩
    refine ⟨times ∘ retainedOriginalOAtomEquiv split, ?_,
      (retainedOriginal_overlapOrder_iff split times).mpr ordered⟩
    intro atom
    exact contacts (retainedOriginalOAtomEquiv split atom)
  · rintro ⟨times, contacts, ordered⟩
    let globalTimes := times ∘ (retainedOriginalOAtomEquiv split).symm
    have pulled : globalTimes ∘ retainedOriginalOAtomEquiv split = times := by
      funext atom
      exact congrArg times ((retainedOriginalOAtomEquiv split).symm_apply_apply atom)
    refine ⟨globalTimes, ?_, (retainedOriginal_overlapOrder_iff split globalTimes).mp (pulled.symm ▸ ordered)⟩
    intro atom
    obtain ⟨localAtom, rfl⟩ := (retainedOriginalOAtomEquiv split).surjective atom
    have tag : split.trace.canonicalTargetOAtomEquivSet
        (retainedOriginalOAtomEquiv split localAtom).1 =
        split.realization.retainedOAtomEquivSelectionForestEdge localAtom.1 := rfl
    dsimp only
    erw [tag]
    simpa only [globalTimes, Function.comp_apply, Equiv.symm_apply_apply] using contacts localAtom

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
