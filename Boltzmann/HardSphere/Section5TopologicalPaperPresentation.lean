module

public import Boltzmann.HardSphere.Section5ActualAEJoinedPairPresentation
public import Boltzmann.HardSphere.Section5PaperOIndexingPresentation

/-!
# Complete body paper weight under physical presentation changes

The original O contacts are transported at their actual times, retaining
both joined-pair orientations. Their original order is therefore preserved.
The existing actual time-choice theorem then compares all three original
paper factors on one physical-input conull set. No first-contact convention,
order certificate or support restriction is added to the original weight.
These are the body-event time objects and literal factors. Canonical docking,
physical transport, indexing and original O-order are existing shared results.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  {first second : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N}
  {d : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
  {Lambda Gamma : ℕ} {tau : ℝ≥0} {initial : Definition51FullConfiguration d N}

/-- Transport genuine original O contacts through the actual canonical
boundaries, keeping every physical time. The interaction witnesses are
constructed using the proved timed event equivalence. -/
def PaperOverlapTimeRealization.physicalPresentationMap
    (iso : PhysicalLabeledMoleculeIso first.1 second.1)
    {firstIndex : Definition57ExactPaperOAtomIndexing
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first)}
    (secondIndex : Definition57ExactPaperOAtomIndexing
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule second))
    (times : PaperOverlapTimeRealization
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first)
      (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary
      hd positive Lambda Gamma tau initial firstIndex) :
    PaperOverlapTimeRealization
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule second)
      (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary
      hd positive Lambda Gamma tau initial secondIndex := by
  let firstM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule first
  let secondM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule second
  let secondBoundary := (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary
  let atoms := definition57ExactLayerOAtomEquiv (source := firstM) (target := secondM) iso.dataIso.incidenceIso
  have contacts (atom : Definition57LayerOAtom secondM) :
      ∃ context : EdgeContext hd positive Lambda Gamma tau
          (joinedPairMolecules secondM secondBoundary (secondIndex.joinedPair atom)) initial,
        EdgeInteraction context (secondBoundary.joinedPair (secondIndex.joinedPair atom)).firstEdge
            (secondBoundary.joinedPair (secondIndex.joinedPair atom)).secondEdge ∧
          EdgePrecollisionAt context (secondBoundary.joinedPair (secondIndex.joinedPair atom)).firstEdge
            (secondBoundary.joinedPair (secondIndex.joinedPair atom)).secondEdge
            (times.overlapTime (atoms.symm atom)) := by
    have mapped := (physicalCreatedJoinedPairTimedEvent_presentation_iff hd positive Lambda Gamma tau
      iso (firstIndex.joinedPair (atoms.symm atom)) initial (times.overlapTime (atoms.symm atom))).mp
      ⟨(times.interaction (atoms.symm atom)).context, (times.interaction (atoms.symm atom)).interaction,
        times.actualPrecollision (atoms.symm atom)⟩
    have indexing := paperOAtomIndexing_joinedPair_presentation iso.dataIso firstIndex secondIndex (atoms.symm atom)
    change secondIndex.joinedPair (atoms (atoms.symm atom)) = _ at indexing
    rw [atoms.apply_symm_apply] at indexing
    rw [← indexing] at mapped
    exact mapped
  exact {
    interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
    overlapTime := fun atom => times.overlapTime (atoms.symm atom)
    actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }

/-- The transported original atom retains precisely its source contact time. -/
theorem PaperOverlapTimeRealization.physicalPresentationMap_time
    (iso : PhysicalLabeledMoleculeIso first.1 second.1)
    {firstIndex : Definition57ExactPaperOAtomIndexing
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first)}
    (secondIndex : Definition57ExactPaperOAtomIndexing
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule second))
    (times : PaperOverlapTimeRealization
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first)
      (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary
      hd positive Lambda Gamma tau initial firstIndex)
    (atom : Definition57LayerOAtom (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first)) :
    (times.physicalPresentationMap iso secondIndex).overlapTime
        (definition57ExactLayerOAtomEquiv iso.dataIso.incidenceIso atom) = times.overlapTime atom := by
  exact congrArg times.overlapTime
    ((definition57ExactLayerOAtomEquiv (source := definition510Equation525PhysicalCreatedTargetOneLayerMolecule first)
      (target := definition510Equation525PhysicalCreatedTargetOneLayerMolecule second)
      iso.dataIso.incidenceIso).symm_apply_apply atom)

private theorem paperWeightAtRealization_eq_cluster_order
    {M : Definition57OneLayerMolecule ell}
    {boundary : Definition57ExactEquation510CarrierBoundary N ell M}
    {indexing : Definition57ExactPaperOAtomIndexing M}
    (times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing) :
    paperWeightAtRealization M boundary hd positive Lambda Gamma tau times =
      clusterSupportIndicator M boundary hd positive Lambda Gamma tau initial *
        definition57PropositionIndicator (Definition57OverlapOrderEvent M times.overlapTime) := by
  have pairs : (∏ pair : Definition57ExactJoinedClusterEdgePair M,
      definition57PropositionIndicator
        (JoinedPairInteractionEvent M boundary hd positive Lambda Gamma tau initial pair)) = 1 := by
    apply Finset.prod_eq_one
    intro pair _
    exact (definition57PropositionIndicator_eq_one_iff _).mpr (times.pairEvent pair)
  simp only [paperWeightAtRealization, pairs, mul_one]

/-- The complete literal actual paper weights agree on one physical-input
conull set. Genuine O clocks, their original order and all cluster/pair
factors are derived; neither support nor the desired equality is assumed. -/
theorem ae_physicalCreatedPaperWeight_presentation_eq
    (hd : 2 ≤ d) (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (iso : PhysicalLabeledMoleculeIso first.1 second.1)
    (firstIndex : Definition57ExactPaperOAtomIndexing
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first))
    (secondIndex : Definition57ExactPaperOAtomIndexing
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule second)) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first)
          (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary
          hd positive Lambda Gamma tau initial firstIndex =
        paperWeight (definition510Equation525PhysicalCreatedTargetOneLayerMolecule second)
          (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary
          hd positive Lambda Gamma tau initial secondIndex := by
  let firstM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule first
  let secondM := definition510Equation525PhysicalCreatedTargetOneLayerMolecule second
  let firstBoundary := (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary
  let secondBoundary := (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary
  filter_upwards [ae_paperWeight_eq_atRealization firstM firstBoundary hd positive Lambda Gamma tau firstIndex,
    ae_paperWeight_eq_atRealization secondM secondBoundary hd positive Lambda Gamma tau secondIndex]
    with initial sourceChoice targetChoice
  by_cases existsTimes : Nonempty
      (PaperOverlapTimeRealization firstM firstBoundary hd positive Lambda Gamma tau initial firstIndex)
  · let times := Classical.choice existsTimes
    let mapped : PaperOverlapTimeRealization secondM secondBoundary hd positive Lambda Gamma tau initial secondIndex :=
      times.physicalPresentationMap (first := first) (second := second) iso secondIndex
    have order := overlapOrderEvent_presentation_iff (source := firstM) (target := secondM)
      iso.dataIso times.overlapTime mapped.overlapTime
      (times.physicalPresentationMap_time (first := first) (second := second) iso secondIndex)
    rw [sourceChoice times, targetChoice mapped, paperWeightAtRealization_eq_cluster_order,
      paperWeightAtRealization_eq_cluster_order,
      physicalCreatedClusterSupportIndicator_presentation_eq hd positive Lambda Gamma tau iso initial,
      propext order]
  · have noTarget : ¬ Nonempty
        (PaperOverlapTimeRealization secondM secondBoundary hd positive Lambda Gamma tau initial secondIndex) := by
      rintro ⟨times⟩
      exact existsTimes ⟨times.physicalPresentationMap iso.symm firstIndex⟩
    rw [paperWeight, dite_eq_right existsTimes, paperWeight, dite_eq_right noTarget]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
