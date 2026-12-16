module

public import Boltzmann.HardSphere.Section5TracePaperPairSupport

/-!
# Full paper support of the actual chronological creation

The original selected contacts give the second factor at their actual times.
The constructed chronology supplies the literal third factor. Uniqueness on
the finite original overlap carrier makes the total paper weight equal one
on one input conull set before ALL actual constructions and time choices.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

namespace ActualChronologicalCreation

variable {d N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon} {Lambda Gamma : ℕ}
  {tau : PositiveLayerWidth} {initial : Definition51FullConfiguration d N}
  {witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
    ActualMoleculeWitness hd positive Lambda Gamma tau.1
      ((definition55CanonicalIndexedComponentFamily base).component index) initial}
  {G : Finset (Definition510PossibleOverlap base)}
  (created : ActualChronologicalCreation base hd positive Lambda Gamma tau initial witnesses G)

/-- The paper O times are the SAME selected original contacts, with actual
positive interactions on the exact reconstructed edge pieces. -/
def tracePaperTimeRealization
    (indexing : Definition57ExactPaperOAtomIndexing created.oneLayer)
    (interactions : ∀ overlap ∈ G, PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial) :
    PaperOverlapTimeRealization created.oneLayer
      (definition510CreationTrace_carrierBoundary created.oneLayer created.trace)
      hd positive Lambda Gamma tau.1 initial indexing := by
  let boundary := definition510CreationTrace_carrierBoundary created.oneLayer created.trace
  have contacts (atom : Definition57LayerOAtom created.oneLayer) :
      ∃ context : EdgeContext hd positive Lambda Gamma tau.1
          (joinedPairMolecules created.oneLayer boundary (indexing.joinedPair atom)) initial,
        EdgeInteraction context (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
            (boundary.joinedPair (indexing.joinedPair atom)).secondEdge ∧
          EdgePrecollisionAt context (boundary.joinedPair (indexing.joinedPair atom)).firstEdge
            (boundary.joinedPair (indexing.joinedPair atom)).secondEdge
            (created.times (Sum.inr (created.trace.canonicalTargetOAtomEquivSet atom.1))) := by
    apply (creationTrace_joinedPairTimedEvent_iff base created.oneLayer created.trace
      hd positive Lambda Gamma tau.1 initial indexing atom _).mpr
    let overlap := created.trace.canonicalTargetOAtomEquivSet atom.1
    obtain ⟨context, interaction⟩ := interactions overlap.1 overlap.2
    exact ⟨context, interaction, (edgePrecollisionAt_context_iff
      (canonicalOverlapContext base witnesses overlap.1) context _ _ _).mp (created.oContacts overlap)⟩
  exact {
    interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
    overlapTime := fun atom => created.times (Sum.inr (created.trace.canonicalTargetOAtomEquivSet atom.1))
    actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }

/-- All three original paper factors are one at the actual constructed
realization. This retains the original 1_prec and is pointwise. -/
theorem tracePaperWeightAtRealization_eq_one
    (indexing : Definition57ExactPaperOAtomIndexing created.oneLayer)
    (interactions : ∀ overlap ∈ G, PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial) :
    paperWeightAtRealization created.oneLayer
      (definition510CreationTrace_carrierBoundary created.oneLayer created.trace)
      hd positive Lambda Gamma tau.1 (created.tracePaperTimeRealization indexing interactions) = 1 := by
  have pairs : (∏ pair, definition57PropositionIndicator
      (JoinedPairInteractionEvent created.oneLayer
        (definition510CreationTrace_carrierBoundary created.oneLayer created.trace)
        hd positive Lambda Gamma tau.1 initial pair)) = 1 := by
    apply Finset.prod_eq_one
    intro pair _
    exact (definition57PropositionIndicator_eq_one_iff _).mpr
      ((created.tracePaperTimeRealization indexing interactions).pairEvent pair)
  have order := (definition57PropositionIndicator_eq_one_iff _).mpr created.overlapOrder
  change _ * _ * definition57PropositionIndicator (Definition57OverlapOrderEvent created.oneLayer
    (fun atom => created.times (Sum.inr (created.trace.canonicalTargetOAtomEquivSet atom.1)))) = 1
  rw [created.clusterSupport_eq_one, pairs, order]
  norm_num

end ActualChronologicalCreation

/-- ONE original-input conull set precedes every actual creation and EVERY
paper time realization on its trace boundary. All such full weights equal
one, so the conclusion also applies to realizations transported from another
complete deletion. -/
theorem ae_actualCreation_tracePaperRealizationWeight_eq_one
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
          ActualMoleculeWitness hd positive Lambda Gamma tau.1
            ((definition55CanonicalIndexedComponentFamily base).component index) initial)
        (G : Finset (Definition510PossibleOverlap base))
        (created : ActualChronologicalCreation base hd positive Lambda Gamma tau initial witnesses G)
        (indexing : Definition57ExactPaperOAtomIndexing created.oneLayer)
        (times : PaperOverlapTimeRealization created.oneLayer
          (definition510CreationTrace_carrierBoundary created.oneLayer created.trace)
          hd positive Lambda Gamma tau.1 initial indexing),
          paperWeightAtRealization created.oneLayer
            (definition510CreationTrace_carrierBoundary created.oneLayer created.trace)
            hd positive Lambda Gamma tau.1 times = 1 := by
  have unique := ae_all_iff.mpr (fun overlap : Definition510PossibleOverlap base =>
    ae_edgePrecollisionAt_time_unique hd positive Lambda Gamma tau.1 (possibleOverlapMolecules base overlap))
  filter_upwards [unique] with initial unique
  intro witnesses G created indexing times
  have clocks : times.overlapTime =
      fun atom => created.times (Sum.inr (created.trace.canonicalTargetOAtomEquivSet atom.1)) := by
    funext atom
    obtain ⟨context, _interaction, contact⟩ :=
      (creationTrace_joinedPairTimedEvent_iff base created.oneLayer created.trace
        hd positive Lambda Gamma tau.1 initial indexing atom (times.overlapTime atom)).mp
        ⟨(times.interaction atom).context, (times.interaction atom).interaction,
          times.actualPrecollision atom⟩
    let overlap := created.trace.canonicalTargetOAtomEquivSet atom.1
    exact unique overlap.1 context (canonicalOverlapContext base witnesses overlap.1)
      _ _ _ _ contact (created.oContacts overlap)
  have pairs : (∏ pair, definition57PropositionIndicator
      (JoinedPairInteractionEvent created.oneLayer
        (definition510CreationTrace_carrierBoundary created.oneLayer created.trace)
        hd positive Lambda Gamma tau.1 initial pair)) = 1 := by
    apply Finset.prod_eq_one
    intro pair _
    exact (definition57PropositionIndicator_eq_one_iff _).mpr (times.pairEvent pair)
  unfold paperWeightAtRealization
  rw [created.clusterSupport_eq_one, pairs, clocks,
    (definition57PropositionIndicator_eq_one_iff _).mpr created.overlapOrder]
  norm_num

/-- ONE original-input AE set precedes every witness, selected set,
constructed target, indexing and positive-interaction choice. The COMPLETE
total paper weight at its genuine trace boundary is exactly one. -/
theorem ae_actualCreation_tracePaperWeight_eq_one
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
          ActualMoleculeWitness hd positive Lambda Gamma tau.1
            ((definition55CanonicalIndexedComponentFamily base).component index) initial)
        (G : Finset (Definition510PossibleOverlap base))
        (created : ActualChronologicalCreation base hd positive Lambda Gamma tau initial witnesses G)
        (indexing : Definition57ExactPaperOAtomIndexing created.oneLayer),
        (∀ overlap ∈ G, PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial) →
          paperWeight created.oneLayer (definition510CreationTrace_carrierBoundary created.oneLayer created.trace)
            hd positive Lambda Gamma tau.1 initial indexing = 1 := by
  filter_upwards [ae_actualCreation_tracePaperRealizationWeight_eq_one base hd positive Lambda Gamma tau]
    with initial weight
  intro witnesses G created indexing interactions
  have existsTimes := Nonempty.intro (created.tracePaperTimeRealization indexing interactions)
  rw [paperWeight, dite_eq_left existsTimes]
  exact weight witnesses G created indexing (Classical.choice existsTimes)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
