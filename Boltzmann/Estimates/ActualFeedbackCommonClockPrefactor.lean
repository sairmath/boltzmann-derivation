module

public import Boltzmann.Estimates.ActualSingleLayerFeedbackForest
public import Boltzmann.Estimates.ActualSplitDeletionEnergy
public import Boltzmann.Estimates.ActualForestIncidentSubquadratic
public import Boltzmann.Estimates.ActualDeletionBoundarySubquadratic
public import Boltzmann.Molecule.ActualSplitDeletionClock
public import Boltzmann.Estimates.ActualForestCommonClockPrefactor

/-!
# One actual feedback partition and prefactor for velocities and clocks

Locked arXiv:2408.07818v3, printed92--93, equations(9.97)--(9.99).
Choose the original C-only removal set and its genuine split-line output,
then choose ONE alternating partition using the proved native clock-product
construction. Its exact geometry and original-boundary properties also feed
the incident velocity estimate. No independently selected velocity partition
is substituted for these pieces.

The explicit B is the product of the same original-label block count factors
to power5/6 and c to each block cardinality. Cover and disjointness prove its
equality with the velocity prefactor, and the existing scalar cancellation
proves the clock estimate for this identical B. All choices precede dimension,
velocities, cutoff, real clock-loss parameters and omitted coordinates.

The removal count is bounded by the sum of exact original cluster ranks.
Local energy and O-slot copying give the original incident-end 4/3 exponent;
the explicit velocity cutoff charges each removed atom by 1+2V. Empty edges
remain in the actual output and are not charged as incident ends.

Clock bounds cover the native output and its exactly identified ORIGINAL
retained-block projection, not the entire original molecule's clock domain.
No recombination with removed clocks, multilayer assembly, source-measure law,
momentum law or complete Proposition9.8 is asserted here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFeedbackCommonClockPrefactor

open Classical MeasureTheory
open ActualAlternatingForestPartition ActualAlternatingForestOriginalBoundary
open ActualForestGaussianProduct (blockClockFactor)
open scoped ENNReal BigOperators

noncomputable section

/-- Construct the feedback set, actual forest partition and explicit B
once, before all velocity and projected-clock parameters. The native clock
and original velocity estimates use exactly this same prefactor. -/
theorem exists_feedback_common_prefactor
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (singleLayer : ∀ atom : data.incidence.Atom, data.layers.atomLayer atom = layer)
    (auxiliaryForest : data.ExactLayerClusterGraphIsForest wellFormed layer)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (rho : ℕ)
    (rankBound : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber wellFormed layer cluster ≤ (rho : ℤ))
    (tau : PositiveLayerWidth) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    ∃ removed : Finset data.incidence.Atom,
      (∀ atom ∈ removed, data.incidence.atomKind atom = .C) ∧
      ((removed.card : ℤ) ≤ ∑ cluster : data.ExactLayerCluster layer,
        data.exactLayerClusterRecollisionNumber wellFormed layer cluster) ∧
      (∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
        atom ∈ Finset.univ \ removed) ∧
      (∀ cluster : data.incidence.DeletedCluster,
        (removed.filter (fun atom => data.incidence.deletedClusterOfEdge
          ((presentations atom).bottomEdgeAtSlot 0) = cluster)).card ≤ rho) ∧
      let selected := Finset.univ \ removed
      let output := data.toyCutOutput wellFormed selected true
      output.WellFormed ∧ output.incidence.NoBondCycle ∧
      ∃ pieces : Finset (Bool × Finset output.incidence.Atom),
        pieces.biUnion Prod.snd = Finset.univ ∧
        Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset output.incidence.Atom)) Prod.snd ∧
        (∀ entry ∈ pieces, BlockProperties output.incidence entry ∧
          OriginalBoundary output.incidence entry) ∧
        ∃ B : ℝ,
          B = ∏ entry ∈ pieces,
            blockClockFactor output.incidence entry ^ (5 / 6 : ℝ) * c ^ entry.2.card ∧
          1 ≤ B ∧
          (∀ (d : ℕ) (velocity : data.incidence.Edge → Velocity d) (V : ℝ),
            0 ≤ V → (∀ edge : data.incidence.Edge, ‖velocity edge‖ ≤ V) →
            (∀ atom : data.incidence.Atom,
              ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
                  ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
                ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
                  ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
            (∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
              velocity ((presentations atom).bottomEdgeAtSlot slot) =
                velocity ((presentations atom).topEdgeAtSlot slot)) →
            (∏ atom : data.incidence.Atom,
              (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
                velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
              (1 + 2 * V) ^ removed.card * B *
                Real.exp (c * (1 + 8 * (rho : ℝ)) *
                  ((∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
                      ∃ atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge),
                    ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
                    ∑ edge ∈ data.incidence.topEndEdges.filter (fun edge =>
                      ∃ atom, data.incidence.EdgeAtAtomOnSide atom .top edge),
                      ‖velocity edge‖ ^ (4 / 3 : ℝ)))) ∧
          ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
            (data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
            (∀ omitted : Finset output.incidence.Atom,
              ENNReal.ofReal B *
                  volume (ActualProjectedClockDomain.projectedDomain output.layers tau omitted) ≤
                ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ selected.card *
                  L ^ ((K + 1) * (omitted.card : ℝ)))) ∧
            (∀ omitted : Finset data.incidence.Atom,
              ENNReal.ofReal B * volume
                  (ActualPartitionProjectedClockVolume.projectedBlockClockDomain
                    data.layers tau selected omitted) ≤
                ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ selected.card *
                  L ^ ((K + 1) * ((selected ∩ omitted).card : ℝ)))) := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  have cOne : 1 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have cNonnegative : 0 ≤ c := zero_le_one.trans cOne
  obtain ⟨removed, cOnly, totalCount, oRetained, budget, outputWellFormed, forest, feedbackBound⟩ :=
    ActualSingleLayerFeedbackForest.exists_C_only_feedback_forest_and_fourThird_bound
      data wellFormed layer singleLayer auxiliaryForest presentations rho rankBound
  let selected := Finset.univ \ removed
  let output := data.toyCutOutput wellFormed selected true
  have outputLayer (atom : output.incidence.Atom) :
      (output.layers.atomLayer atom).1 = layer.1 := by
    rw [data.toyCutOutput_atomLayer wellFormed selected true atom,
      singleLayer]
  obtain ⟨pieces, cover, disjoint, geometry, clockBound⟩ :=
    ActualForestProjectedClockProduct.exists_partition_projected_clock_product_bound
      output outputWellFormed forest tau layer.1 outputLayer
  let B := ∏ entry ∈ pieces,
    blockClockFactor output.incidence entry ^ (5 / 6 : ℝ) * c ^ entry.2.card
  have clocks := ActualForestCommonClockPrefactor.same_prefactor_projected_volume_le_real_power_loss
    output tau pieces cover disjoint clockBound c cOne
  have bOne : 1 ≤ B := clocks.1
  have bNonnegative : 0 ≤ B := zero_le_one.trans bOne
  have atomCard : Fintype.card output.incidence.Atom = output.incidence.atomCount := by
    simpa only [RawIncidence.atomFinset, Finset.card_univ] using output.incidence.card_atomFinset
  have outputCount : output.incidence.atomCount = selected.card := by
    let names : output.incidence.Atom ≃ ↥selected :=
      (data.toyCutOutputAtoms wellFormed selected true).trans
        (Equiv.subtypeEquivRight fun atom => by simp)
    calc
      _ = Fintype.card output.incidence.Atom := atomCard.symm
      _ = Fintype.card ↥selected := Fintype.card_congr names
      _ = _ := Fintype.card_coe selected
  have totalAtoms : (∑ entry ∈ pieces, entry.2.card) = output.incidence.atomCount := by
    rw [← Finset.card_biUnion disjoint, cover, Finset.card_univ, atomCard]
  have countNonnegative (entry : Bool × Finset output.incidence.Atom) :
      0 ≤ blockClockFactor output.incidence entry :=
    Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have prefactor : B =
      (∏ entry ∈ pieces, blockClockFactor output.incidence entry) ^ (5 / 6 : ℝ) *
        c ^ output.incidence.atomCount := by
    dsimp only [B]
    rw [Finset.prod_mul_distrib,
      Real.finsetProd_rpow pieces (blockClockFactor output.incidence)
        (fun entry _ => countNonnegative entry),
      Finset.prod_pow_eq_pow_sum, totalAtoms]
  refine ⟨removed, cOnly, totalCount, oRetained, budget, outputWellFormed, forest,
    pieces, cover, disjoint, geometry, B, rfl, bOne, ?_, ?_⟩
  · intro d velocity V vNonnegative speedBound localEnergy oSerial
    let family := data.toyCutOutputBranchPresentationFamily wellFormed selected true presentations
    let v := fun edge => velocity (data.toyCutOutputEdgeOriginal wellFormed selected true edge)
    let factor : data.incidence.Atom → ℝ := fun atom =>
      1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖
    let bottomEnergy := ∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
      ∃ atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge), ‖velocity edge‖ ^ (4 / 3 : ℝ)
    let topEnergy := ∑ edge ∈ data.incidence.topEndEdges.filter (fun edge =>
      ∃ atom, data.incidence.EdgeAtAtomOnSide atom .top edge), ‖velocity edge‖ ^ (4 / 3 : ℝ)
    let feedbackEnergy := ∑ edge ∈ ActualClusterFeedbackEnergySum.feedbackBonds
      data.incidence removed, ‖velocity edge‖ ^ (4 / 3 : ℝ)
    let targetEnergy :=
      (∑ edge ∈ output.incidence.bottomEndEdges.filter (fun edge =>
        ∃ atom, output.incidence.EdgeAtAtomOnSide atom .bottom edge), ‖v edge‖ ^ (4 / 3 : ℝ)) +
        ∑ edge ∈ output.incidence.topEndEdges.filter (fun edge =>
          ∃ atom, output.incidence.EdgeAtAtomOnSide atom .top edge), ‖v edge‖ ^ (4 / 3 : ℝ)
    have factorNonnegative : ∀ atom, 0 ≤ factor atom :=
      fun _ => add_nonneg zero_le_one (norm_nonneg _)
    have topNonnegative : 0 ≤ topEnergy :=
      Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    have transport := ActualSplitDeletionEnergy.output_local_energy_and_original_product
      data wellFormed selected presentations velocity (fun atom _ => localEnergy atom)
    have retainedEstimate := ActualForestIncidentSubquadratic.subquadratic_product_le_incident_ends
      output outputWellFormed forest pieces cover disjoint
      (fun entry member => (geometry entry member).1)
      (fun entry member => (geometry entry member).2) family v transport.1
    have retained : (∏ atom ∈ selected, factor atom) ≤ B * Real.exp (c * targetEnergy) := by
      rw [prefactor]
      dsimp only at retainedEstimate
      rw [transport.2.1] at retainedEstimate
      exact retainedEstimate
    have boundary : targetEnergy ≤ (bottomEnergy + topEnergy) + feedbackEnergy :=
      ActualDeletionBoundarySubquadratic.incident_fourThird_le_original_plus_feedback
        data wellFormed removed velocity
    have feedback : feedbackEnergy ≤ (8 * (rho : ℝ)) * bottomEnergy :=
      feedbackBound d velocity localEnergy oSerial
    have boundaryBound : targetEnergy ≤ (1 + 8 * (rho : ℝ)) * (bottomEnergy + topEnergy) := by
      have extra : 0 ≤ (8 * (rho : ℝ)) * topEnergy :=
        mul_nonneg (by positivity) topNonnegative
      nlinarith
    have exponential : Real.exp (c * targetEnergy) ≤
        Real.exp (c * (1 + 8 * (rho : ℝ)) * (bottomEnergy + topEnergy)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ c * ((1 + 8 * (rho : ℝ)) * (bottomEnergy + topEnergy)) :=
          mul_le_mul_of_nonneg_left boundaryBound cNonnegative
        _ = _ := by ring
    have retainedBound : (∏ atom ∈ selected, factor atom) ≤
        B * Real.exp (c * (1 + 8 * (rho : ℝ)) * (bottomEnergy + topEnergy)) :=
      retained.trans (mul_le_mul_of_nonneg_left exponential bNonnegative)
    have removedBound : (∏ atom ∈ removed, factor atom) ≤ (1 + 2 * V) ^ removed.card := by
      calc
        _ ≤ ∏ _atom ∈ removed, (1 + 2 * V) := by
          apply Finset.prod_le_prod₀ (fun atom _ => factorNonnegative atom)
          intro atom _member
          have pair : ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
              velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ≤ 2 * V := by
            calc
              _ ≤ ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ +
                  ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ := norm_sub_le _ _
              _ ≤ V + V := add_le_add (speedBound _) (speedBound _)
              _ = 2 * V := by ring
          exact add_le_add (le_refl 1) pair
        _ = _ := by simp only [Finset.prod_const]
    have split : (∏ atom : data.incidence.Atom, factor atom) =
        (∏ atom ∈ removed, factor atom) * ∏ atom ∈ selected, factor atom := by
      have identity := Finset.prod_sdiff (f := factor) (Finset.subset_univ removed)
      exact identity.symm.trans (mul_comm _ _)
    change (∏ atom : data.incidence.Atom, factor atom) ≤
      (1 + 2 * V) ^ removed.card * B *
        Real.exp (c * (1 + 8 * (rho : ℝ)) * (bottomEnergy + topEnergy))
    calc
      _ = (∏ atom ∈ removed, factor atom) * ∏ atom ∈ selected, factor atom := split
      _ ≤ (1 + 2 * V) ^ removed.card *
          (B * Real.exp (c * (1 + 8 * (rho : ℝ)) * (bottomEnergy + topEnergy))) :=
        mul_le_mul removedBound retainedBound
          (Finset.prod_nonneg (fun atom _ => factorNonnegative atom))
          (pow_nonneg (by linarith) _)
      _ = _ := by ring
  · intro L K oneLeL exponentNonnegative countBound inverseWidthBound
    have selectedCount : selected.card ≤ data.incidence.atomCount := by
      calc
        _ ≤ (Finset.univ : Finset data.incidence.Atom).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = _ := by
          simpa only [RawIncidence.atomFinset] using data.incidence.card_atomFinset
    have outputCountBound : (output.incidence.atomCount : ℝ) ≤ L ^ K := by
      rw [outputCount]
      exact (by exact_mod_cast selectedCount : (selected.card : ℝ) ≤
        (data.incidence.atomCount : ℝ)).trans countBound
    have native := clocks.2 L K oneLeL exponentNonnegative outputCountBound inverseWidthBound
    have nativeBound (omitted : Finset output.incidence.Atom) :
        ENNReal.ofReal B *
            volume (ActualProjectedClockDomain.projectedDomain output.layers tau omitted) ≤
          ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ selected.card *
            L ^ ((K + 1) * (omitted.card : ℝ))) := by
      have estimate : ENNReal.ofReal B *
          volume (ActualProjectedClockDomain.projectedDomain output.layers tau omitted) ≤
        ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ output.incidence.atomCount *
          L ^ ((K + 1) * (omitted.card : ℝ))) := native omitted
      exact estimate.trans_eq (congrArg (fun n : ℕ =>
        ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ n * L ^ ((K + 1) * (omitted.card : ℝ))))
        outputCount)
    refine ⟨nativeBound, ?_⟩
    intro omitted
    rw [ActualSplitDeletionClock.volume_projectedBlockClockDomain_eq_native
      data wellFormed selected omitted tau]
    have estimate :=
      nativeBound (ActualSplitDeletionClock.nativeOmitted data wellFormed selected omitted)
    rw [ActualSplitDeletionClock.nativeOmitted_card] at estimate
    exact estimate

end

end Boltzmann.Molecule.ActualFeedbackCommonClockPrefactor
