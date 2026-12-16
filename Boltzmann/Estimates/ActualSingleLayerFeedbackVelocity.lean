module

public import Boltzmann.Estimates.ActualSingleLayerFeedbackForest
public import Boltzmann.Estimates.ActualSplitDeletionEnergy
public import Boltzmann.Estimates.ActualForestIncidentSubquadratic
public import Boltzmann.Estimates.ActualDeletionBoundarySubquadratic

/-!
# Actual single-layer feedback deletion and the velocity product

Locked arXiv:2408.07818v3, printed93, Proposition9.8 Part3, equation(9.98).
The removal set is constructed from the original exact layer clusters,
and the alternating partition is constructed on its actual split-line
forest output. BOTH choices precede the dimension, velocities and cutoff.
Their original total and cluster budgets, output certificate and block factors are
retained in the conclusion, rather than assumed as an analytic interface.

Original local energy transports through the literal output slot readers.
The surviving incoming product is exactly the product over the original
complement of the removed set. Each removed atom contributes at most
1+2V under the explicit original speed cutoff. The actual incident-end
estimate, coefficient-one deletion boundary comparison and cluster feedback
estimate give the original two-sided incident 4/3 exponent with multiplier
1+8*rho. No isolated empty end is charged or removed from the carrier.

The factor c raised to the retained atom count is enlarged to c raised
to the ORIGINAL atom count using c>=1 and the derived count equality.
No momentum, target well-formedness, forest, partition, new boundary law,
or velocity-product estimate is an input. The original auxiliary-cluster
forest and exact rank bound remain explicit paper hypotheses. This is
the single-layer velocity step only, not the clock or multilayer assembly
or complete Proposition9.8.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleLayerFeedbackVelocity

open Classical
open ActualAlternatingForestPartition ActualAlternatingForestOriginalBoundary
open ActualForestGaussianProduct (blockClockFactor)
open scoped BigOperators

noncomputable section

/-- Construct the actual feedback forest and its SAME alternating blocks
before the velocity parameters. The whole original incoming product has
the explicit removed-atom cutoff and original incident-boundary exponent
of the single-layer argument, with no supplied target or analytic law. -/
theorem exists_feedback_partition_velocity_bound
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (singleLayer : ∀ atom : data.incidence.Atom, data.layers.atomLayer atom = layer)
    (auxiliaryForest : data.ExactLayerClusterGraphIsForest wellFormed layer)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (rho : ℕ)
    (rankBound : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber wellFormed layer cluster ≤ (rho : ℤ)) :
    ∃ removed : Finset data.incidence.Atom,
      (∀ atom ∈ removed, data.incidence.atomKind atom = .C) ∧
      ((removed.card : ℤ) ≤ ∑ cluster : data.ExactLayerCluster layer,
        data.exactLayerClusterRecollisionNumber wellFormed layer cluster) ∧
      (∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
        atom ∈ Finset.univ \ removed) ∧
      (∀ cluster : data.incidence.DeletedCluster,
        (removed.filter (fun atom => data.incidence.deletedClusterOfEdge
          ((presentations atom).bottomEdgeAtSlot 0) = cluster)).card ≤ rho) ∧
      let output := data.toyCutOutput wellFormed (Finset.univ \ removed) true
      output.WellFormed ∧ output.incidence.NoBondCycle ∧
      ∃ pieces : Finset (Bool × Finset output.incidence.Atom),
        pieces.biUnion Prod.snd = Finset.univ ∧
        Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset output.incidence.Atom)) Prod.snd ∧
        (∀ entry ∈ pieces, BlockProperties output.incidence entry ∧
          OriginalBoundary output.incidence entry) ∧
        ∀ (d : ℕ) (velocity : data.incidence.Edge → Velocity d) (V : ℝ),
          0 ≤ V → (∀ edge : data.incidence.Edge, ‖velocity edge‖ ≤ V) →
          (∀ atom : data.incidence.Atom,
            ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
                ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
              ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
                ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
          (∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
            velocity ((presentations atom).bottomEdgeAtSlot slot) =
              velocity ((presentations atom).topEdgeAtSlot slot)) →
          let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
          (∏ atom : data.incidence.Atom,
            (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
              velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
            (1 + 2 * V) ^ removed.card *
              (∏ entry ∈ pieces, blockClockFactor output.incidence entry) ^ (5 / 6 : ℝ) *
              c ^ data.incidence.atomCount *
              Real.exp (c * (1 + 8 * (rho : ℝ)) *
                ((∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
                    ∃ atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge),
                  ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
                  ∑ edge ∈ data.incidence.topEndEdges.filter (fun edge =>
                    ∃ atom, data.incidence.EdgeAtAtomOnSide atom .top edge),
                    ‖velocity edge‖ ^ (4 / 3 : ℝ))) := by
  obtain ⟨removed, cOnly, totalCount, oRetained, budget, outputWellFormed, forest, feedbackBound⟩ :=
    ActualSingleLayerFeedbackForest.exists_C_only_feedback_forest_and_fourThird_bound
      data wellFormed layer singleLayer auxiliaryForest presentations rho rankBound
  let selected := Finset.univ \ removed
  let output := data.toyCutOutput wellFormed selected true
  obtain ⟨pieces, cover, disjoint, geometry⟩ :=
    exists_partition_with_original_boundary output.incidence outputWellFormed.parentAcyclic forest
  refine ⟨removed, cOnly, totalCount, oRetained, budget, outputWellFormed, forest,
    pieces, cover, disjoint, ?_, ?_⟩
  · intro entry member
    exact ⟨(geometry entry member).1, (geometry entry member).2.1⟩
  · intro d velocity V vNonnegative speedBound localEnergy oSerial
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let family := data.toyCutOutputBranchPresentationFamily wellFormed selected true presentations
    let v := fun edge => velocity (data.toyCutOutputEdgeOriginal wellFormed selected true edge)
    let factor : data.incidence.Atom → ℝ := fun atom =>
      1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖
    let D := (∏ entry ∈ pieces, blockClockFactor output.incidence entry) ^ (5 / 6 : ℝ)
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
    have cOne : 1 ≤ c := by
      dsimp only [c]
      linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
    have cNonnegative : 0 ≤ c := zero_le_one.trans cOne
    have dNonnegative : 0 ≤ D := by
      apply Real.rpow_nonneg
      apply Finset.prod_nonneg
      intro entry _member
      exact Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
    have factorNonnegative : ∀ atom, 0 ≤ factor atom :=
      fun _ => add_nonneg zero_le_one (norm_nonneg _)
    have topNonnegative : 0 ≤ topEnergy :=
      Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    have transport := ActualSplitDeletionEnergy.output_local_energy_and_original_product
      data wellFormed selected presentations velocity (fun atom _ => localEnergy atom)
    have retainedEstimate := ActualForestIncidentSubquadratic.subquadratic_product_le_incident_ends
      output outputWellFormed forest pieces cover disjoint
      (fun entry member => (geometry entry member).1)
      (fun entry member => (geometry entry member).2.1) family v transport.1
    have retained : (∏ atom ∈ selected, factor atom) ≤
        D * c ^ output.incidence.atomCount * Real.exp (c * targetEnergy) := by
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
    have selectedCount : selected.card ≤ data.incidence.atomCount := by
      calc
        _ ≤ (Finset.univ : Finset data.incidence.Atom).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = _ := by
          simpa only [RawIncidence.atomFinset] using data.incidence.card_atomFinset
    have countPower : c ^ output.incidence.atomCount ≤ c ^ data.incidence.atomCount := by
      rw [transport.2.2]
      exact pow_le_pow_right₀ cOne selectedCount
    have retainedBound : (∏ atom ∈ selected, factor atom) ≤
        D * c ^ data.incidence.atomCount *
          Real.exp (c * (1 + 8 * (rho : ℝ)) * (bottomEnergy + topEnergy)) :=
      retained.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left countPower dNonnegative) exponential
        (Real.exp_pos _).le (mul_nonneg dNonnegative (pow_nonneg cNonnegative _)))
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
      have identity := Finset.prod_sdiff (f := factor)
        (Finset.subset_univ removed)
      exact identity.symm.trans (mul_comm _ _)
    change (∏ atom : data.incidence.Atom, factor atom) ≤
      (1 + 2 * V) ^ removed.card * D * c ^ data.incidence.atomCount *
        Real.exp (c * (1 + 8 * (rho : ℝ)) * (bottomEnergy + topEnergy))
    calc
      _ = (∏ atom ∈ removed, factor atom) * ∏ atom ∈ selected, factor atom := split
      _ ≤ (1 + 2 * V) ^ removed.card *
          (D * c ^ data.incidence.atomCount *
            Real.exp (c * (1 + 8 * (rho : ℝ)) * (bottomEnergy + topEnergy))) :=
        mul_le_mul removedBound retainedBound
          (Finset.prod_nonneg (fun atom _ => factorNonnegative atom))
          (pow_nonneg (by linarith) _)
      _ = _ := by ring

end

end Boltzmann.Molecule.ActualSingleLayerFeedbackVelocity
