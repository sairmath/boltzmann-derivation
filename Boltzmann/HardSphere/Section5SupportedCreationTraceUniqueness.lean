module

public import Boltzmann.HardSphere.Section5OrderedCreationTraceUniqueness
public import Boltzmann.HardSphere.Section5ActualCreationPaperWeight

/-!
# Actual paper support determines the physical creation target

ONE conull set on the original input precedes all creation traces, complete
deletions and time choices. Nonzero original paper weight supplies genuine
ordered contacts. Original edge-contact uniqueness identifies their times,
and the established reconstruction identifies the complete physical target.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Nonzero total paper weight supplies genuine ordered contacts pointwise. -/
theorem paperWeight_ne_zero_orderedRealization
    {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (indexing : Definition57ExactPaperOAtomIndexing M)
    (supported : paperWeight M boundary hd positive Lambda Gamma tau initial indexing ≠ 0) :
    ∃ times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing,
      Definition57OverlapOrderEvent M times.overlapTime := by
  unfold paperWeight at supported
  split at supported
  next existsTimes =>
    refine ⟨Classical.choice existsTimes, ?_⟩
    have orderNonzero := (mul_ne_zero_iff.mp supported).2
    by_contra noOrder
    exact orderNonzero ((definition57PropositionIndicator_eq_zero_iff _).mpr noOrder)
  next => exact (supported rfl).elim

/-- All genuine paper contacts on every trace read the same original clocks,
with one original-input exceptional set before every target and time choice. -/
theorem ae_creationTrace_realization_originalClocks
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
          ActualMoleculeWitness hd positive Lambda Gamma tau.1
            ((definition55CanonicalIndexedComponentFamily base).component index) initial)
        (G : Finset (Definition510PossibleOverlap base))
        (created : ActualChronologicalCreation base hd positive Lambda Gamma tau initial witnesses G)
        (M : Definition57OneLayerMolecule ell)
        (schedule : Definition510OverlapSchedule base G)
        (trace : Definition510CreationTrace base G schedule M.molecule)
        (indexing : Definition57ExactPaperOAtomIndexing M)
        (times : PaperOverlapTimeRealization M (definition510CreationTrace_carrierBoundary M trace)
          hd positive Lambda Gamma tau.1 initial indexing),
        times.overlapTime = fun atom => created.times (Sum.inr (trace.canonicalTargetOAtomEquivSet atom.1)) := by
  have unique := ae_all_iff.mpr (fun overlap : Definition510PossibleOverlap base =>
    ae_edgePrecollisionAt_time_unique hd positive Lambda Gamma tau.1 (possibleOverlapMolecules base overlap))
  filter_upwards [unique] with initial unique
  intro witnesses G created M schedule trace indexing times
  funext atom
  obtain ⟨context, _interaction, contact⟩ :=
    (creationTrace_joinedPairTimedEvent_iff base M trace hd positive Lambda Gamma tau.1 initial
      indexing atom (times.overlapTime atom)).mp
      ⟨(times.interaction atom).context, (times.interaction atom).interaction, times.actualPrecollision atom⟩
  let overlap := trace.canonicalTargetOAtomEquivSet atom.1
  exact unique overlap.1 context (canonicalOverlapContext base witnesses overlap.1)
    _ _ _ _ contact (created.oContacts overlap)

/-- Every supported trace over the same original base and selected forest
is physically isomorphic to the actual chronological construction. The
exceptional set depends only on the original input and base, not on a target. -/
theorem ae_supportedTrace_physicalIso_actualCreation
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (full : base.1.data.IsFull) (noLinks : base.1.data.incidence.linkCount = 0)
    (roots : ∀ line, base.1.data.layers.IsRootLine line)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
          ActualMoleculeWitness hd positive Lambda Gamma tau.1
            ((definition55CanonicalIndexedComponentFamily base).component index) initial)
        (G : Finset (Definition510PossibleOverlap base))
        (created : ActualChronologicalCreation base hd positive Lambda Gamma tau initial witnesses G)
        (M : Definition57OneLayerMolecule ell)
        (schedule : Definition510OverlapSchedule base G)
        (trace : Definition510CreationTrace base G schedule M.molecule)
        (deletion : AllODeletedCMolecule M.molecule.data)
        (indexing : Definition57ExactPaperOAtomIndexing M),
        paperWeight M (definition57ExactCanonicalCarrierBoundary_of_labels M deletion
            (definition510CreationTrace_labelBounds M trace)
            (definition510CreationTrace_labelInjective M trace))
          hd positive Lambda Gamma tau.1 initial indexing ≠ 0 →
        Nonempty (PhysicalLabeledMoleculeIso M.molecule created.target) := by
  filter_upwards [ae_creationTrace_realization_originalClocks base hd positive Lambda Gamma tau]
    with initial sameClocks
  intro witnesses G created M schedule trace deletion indexing supported
  let bounds := definition510CreationTrace_labelBounds M trace
  let injective := definition510CreationTrace_labelInjective M trace
  obtain ⟨times, ordered⟩ := paperWeight_ne_zero_orderedRealization M
    (definition57ExactCanonicalCarrierBoundary_of_labels M deletion bounds injective)
    hd positive Lambda Gamma tau.1 initial indexing supported
  let mapped := times.canonicalDeletionMap M deletion trace.allODeletedCMolecule bounds injective
    trace.target_labelSet_eq_full hd positive Lambda Gamma tau.1 initial
  have clocks := sameClocks witnesses G created M schedule trace indexing mapped
  have originalOrder : Definition57OverlapOrderEvent M
      (fun atom => created.times (Sum.inr (trace.canonicalTargetOAtomEquivSet atom.1))) := by
    rw [← clocks]
    exact ordered
  exact created.exists_physicalIso_of_original_order full noLinks roots
    (first := M) (second := created.oneLayer) trace created.trace
    originalOrder created.overlapOrder

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
