module

public import Boltzmann.HardSphere.Section5RestrictedActualContacts
public import Boltzmann.HardSphere.Section5RetainedOriginalOrder
public import Boltzmann.HardSphere.Section5CanonicalPhysicalPaperWeight

/-!
# The actual retained molecule's own ordered paper contacts

Use the existing canonical source split and actual restricted deletion.
All original O atoms survive in the retained part; its own joined pairs
and original order are precisely the original source's timed contacts.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped NNReal
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- The existing canonical restriction of the same source and trace. -/
abbrev canonicalSourceSplit := definition510Equation526PhysicalCanonicalSplitBoundary
  split.source split.two_le_Lambda split.schedule split.trace

/-- The full original source molecule in its actual one layer. -/
abbrev sourceOriginalOneLayer := definition510Equation525PhysicalCreatedTargetOneLayerMolecule
  (definition510Equation525PhysicalForget split.source)

/-- Literal canonical retained component union before the external root marking. -/
abbrev retainedCanonicalOneLayer := restrictedActualOneLayer (sourceOriginalOneLayer split)
  (split.trace.targetRetainedComponents s_le_N)

/-- Its complete deletion is supplied by the published restriction of the
actual original deletion chain, including empty component selections. -/
def retainedCanonicalDeletion : AllODeletedCMolecule (retainedCanonicalOneLayer split).molecule.data :=
  let chain := split.trace.allODeletion.componentRestrictionChain (split.trace.targetRetainedComponents s_le_N)
  ⟨chain.localTarget, chain.localDeletion⟩

/-- Exact inherited ambient bounds of the retained original labels. -/
theorem retainedCanonical_labelBounds (line : (retainedCanonicalOneLayer split).molecule.data.incidence.Line) :
    (retainedCanonicalOneLayer split).molecule.labels line ∈ Finset.Icc 1 N :=
  restrictedActual_labelBounds (sourceOriginalOneLayer split) (split.trace.targetRetainedComponents s_le_N)
    (definition510CreationTrace_labelBounds (sourceOriginalOneLayer split) split.trace) line

/-- The retained molecule's canonical carrier with its independently
constructed complete deletion and literal original physical labels. -/
abbrev retainedCanonicalBoundary := definition57ExactCanonicalCarrierBoundary_of_labels
  (retainedCanonicalOneLayer split) (retainedCanonicalDeletion split)
  (retainedCanonical_labelBounds split) (retainedCanonicalOneLayer split).molecule.labels.injective

/-- Existing selected-forest acyclicity supplies the retained paper indexing. -/
theorem retainedCanonicalIndex : Definition57ExactPaperOAtomIndexing (retainedCanonicalOneLayer split) :=
  definition57ExactPaperOAtomIndexing_of_forest (retainedCanonicalOneLayer split)
    ((canonicalSourceSplit split).realization.retainedWithExternalRoots_exactClusterGraphIsForest split.two_le_Lambda)

/-- The entire original O carrier is retained, with the original atom decoder. -/
def retainedCanonicalOAtomEquiv :
    Definition57LayerOAtom (retainedCanonicalOneLayer split) ≃
      Definition57LayerOAtom (sourceOriginalOneLayer split) :=
  (retainedCanonicalOneLayer split).oAtomEquiv.symm.trans
    ((canonicalSourceSplit split).realization.retainedOAtomEquivTargetOAtom.trans
      (sourceOriginalOneLayer split).oAtomEquiv)

/-- The exact original O order is the retained molecule's own order. -/
theorem retainedCanonical_overlapOrder_iff
    (times : Definition57LayerOAtom (sourceOriginalOneLayer split) → ℝ≥0) :
    Definition57OverlapOrderEvent (retainedCanonicalOneLayer split)
        (times ∘ retainedCanonicalOAtomEquiv split) ↔
      Definition57OverlapOrderEvent (sourceOriginalOneLayer split) times :=
  retainedOriginal_overlapOrder_iff (canonicalSourceSplit split) times

/-- The retained paper index decodes to the SAME original indexed O pair. -/
theorem retainedCanonical_joinedPair_original
    (atom : Definition57LayerOAtom (retainedCanonicalOneLayer split)) :
    definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
        (source := sourceOriginalOneLayer split) (target := retainedCanonicalOneLayer split)
        (canonicalComponentRestrictionRealization (sourceOriginalOneLayer split).molecule.wellFormed
          (split.trace.targetRetainedComponents s_le_N))
        ((retainedCanonicalIndex split).joinedPair atom) =
      (definition510PhysicalCreatedPaperOAtomIndexing split.two_le_Lambda
        (definition510Equation525PhysicalForget split.source)).joinedPair (retainedCanonicalOAtomEquiv split atom) := by
  apply Subtype.ext
  exact definition57ExactOAtomClusterEdgePair_selectedSource
    (source := sourceOriginalOneLayer split) (target := retainedCanonicalOneLayer split)
    (canonicalComponentRestrictionRealization (sourceOriginalOneLayer split).molecule.wellFormed
      (split.trace.targetRetainedComponents s_le_N)) atom

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

/-- Each actual retained paper contact is the original selected contact
at exactly the same time, in either pair orientation. -/
theorem retainedCanonical_timedContact_iff
    (atom : Definition57LayerOAtom (retainedCanonicalOneLayer split)) (time : ℝ≥0) :
    let boundary := retainedCanonicalBoundary split
    let pair := (retainedCanonicalIndex split).joinedPair atom
    let overlap := (split.trace.canonicalTargetOAtomEquivSet (retainedCanonicalOAtomEquiv split atom).1).1
    (∃ context : EdgeContext hd positive parameters.Lambda parameters.Gamma tau
        (joinedPairMolecules (retainedCanonicalOneLayer split) boundary pair) initial,
      EdgeInteraction context (boundary.joinedPair pair).firstEdge (boundary.joinedPair pair).secondEdge ∧
        EdgePrecollisionAt context (boundary.joinedPair pair).firstEdge (boundary.joinedPair pair).secondEdge time) ↔
    (∃ context : EdgeContext hd positive parameters.Lambda parameters.Gamma tau
        (possibleOverlapMolecules (definition510Equation525PhysicalUnderlyingBase split.source.1) overlap) initial,
      EdgeInteraction context (componentEdge _ overlap.firstEdge) (componentEdge _ overlap.secondEdge) ∧
        EdgePrecollisionAt context (componentEdge _ overlap.firstEdge) (componentEdge _ overlap.secondEdge) time) := by
  dsimp only
  have read := restrictedActualJoinedPairTimedEvent_iff hd positive parameters.Lambda parameters.Gamma tau initial
    (sourceOriginalOneLayer split) (split.trace.targetRetainedComponents s_le_N)
    split.trace.allODeletedCMolecule (retainedCanonicalDeletion split)
    (definition510CreationTrace_labelBounds (sourceOriginalOneLayer split) split.trace)
    ((retainedCanonicalIndex split).joinedPair atom) time
  dsimp only at read
  rw [retainedCanonical_joinedPair_original split atom] at read
  exact read.trans (creationTrace_joinedPairTimedEvent_iff
    (definition510Equation525PhysicalUnderlyingBase split.source.1) (sourceOriginalOneLayer split) split.trace
    hd positive parameters.Lambda parameters.Gamma tau initial
    (definition510PhysicalCreatedPaperOAtomIndexing split.two_le_Lambda
      (definition510Equation525PhysicalForget split.source)) (retainedCanonicalOAtomEquiv split atom) time)

/-- The whole source's original order condition is exactly existence of
ordered genuine contacts at the retained molecule's own canonical boundary. -/
theorem sourceOrderedContactEvent_iff_retainedCanonical :
    sourceOrderedContactEvent hd positive tau split initial ↔
      paperOrderedContactEvent (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
        hd positive parameters.Lambda parameters.Gamma tau (retainedCanonicalIndex split) initial := by
  constructor
  · rintro ⟨times, contacts, ordered⟩
    have localContacts (atom : Definition57LayerOAtom (retainedCanonicalOneLayer split)) :=
      (retainedCanonical_timedContact_iff split hd positive tau initial atom
        (times (retainedCanonicalOAtomEquiv split atom))).mpr (contacts (retainedCanonicalOAtomEquiv split atom))
    exact ⟨{
      interaction := fun atom => ⟨Classical.choose (localContacts atom), (Classical.choose_spec (localContacts atom)).1⟩
      overlapTime := times ∘ retainedCanonicalOAtomEquiv split
      actualPrecollision := fun atom => (Classical.choose_spec (localContacts atom)).2 },
      (retainedCanonical_overlapOrder_iff split times).mpr ordered⟩
  · rintro ⟨times, ordered⟩
    let globalTimes := times.overlapTime ∘ (retainedCanonicalOAtomEquiv split).symm
    have pulled : globalTimes ∘ retainedCanonicalOAtomEquiv split = times.overlapTime := by
      funext atom
      exact congrArg times.overlapTime ((retainedCanonicalOAtomEquiv split).symm_apply_apply atom)
    refine ⟨globalTimes, ?_, (retainedCanonical_overlapOrder_iff split globalTimes).mp (pulled.symm ▸ ordered)⟩
    intro atom
    obtain ⟨localAtom, rfl⟩ := (retainedCanonicalOAtomEquiv split).surjective atom
    have contact := (retainedCanonical_timedContact_iff split hd positive tau initial localAtom
      (times.overlapTime localAtom)).mp
      ⟨(times.interaction localAtom).context, (times.interaction localAtom).interaction, times.actualPrecollision localAtom⟩
    have clock : globalTimes (retainedCanonicalOAtomEquiv split localAtom) = times.overlapTime localAtom :=
      congrArg times.overlapTime ((retainedCanonicalOAtomEquiv split).symm_apply_apply localAtom)
    dsimp only
    erw [clock]
    exact contact

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
