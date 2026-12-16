module

public import Boltzmann.Estimates.ActualFeedbackRawClockWitness
public import Boltzmann.Estimates.ActualFeedbackBlockComponent
public import Boltzmann.Estimates.ActualPointwiseWholeClock
public import Boltzmann.Estimates.ActualLayerFeedbackPrefactor

/-!
# The actual layer prefactor needs only the original local component cap

Locked arXiv:2408.07818v3, printed92--94, (9.97)--(9.103).
Choose the actual C-only feedback deletion and its alternating forest
partition ONCE on the original native temporal cut. The richer feedback
witness retains both its original velocity estimate and the raw clock
estimate for these SAME pieces. Literal atom decoding places each piece
inside an original layer component and bounds its cardinality from the
original clauses (1a) and (1c).

The explicit local cap is Lambda_layer^2*(1+Gamma)+Lambda_layer. Only this
cap is compared with L^K: neither the entire layer atom count nor the
global atom count is bounded or supplied. Pointwise split-deletion clock
recombination then restores all actual layer clocks, with existential
omitted coordinates and the original physical window unchanged.

The removed set and SAME B are chosen before dimension, original velocity,
speed cutoff, L, K and omitted sets. The original exact cluster-rank
deletion budget, atomsAt incoming product, and incident native layer-end
4/3 energy are retained from the original layer transport. Synthetic empty
velocities are zero only for the speed bound; all empty components remain.
This is a per-layer endpoint, not multilayer assembly or full Proposition9.8.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerLocalCapPrefactor

open Classical MeasureTheory
open ActualLayerCutEnergyFrontier (cutVelocity)
open scoped ENNReal BigOperators

noncomputable section

/-- The actual feedback choice has a common original velocity and WHOLE
native-layer clock prefactor. Its only size input is the explicit local cap
derived from the source clauses, not the number of atoms in the layer. -/
theorem exists_actual_layer_local_cap_prefactor
    (M : LabeledMolecule) (parameters : MoleculeData.Definition320Parameters)
    (layer : AtomLayer M.data.layers.bounds)
    (clauseA : MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer)
    (clauseC : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) :
    let output := M.data.layerCutMoleculeData M.wellFormed layer
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    ∃ removed : Finset output.incidence.Atom, ∃ B : ℝ,
      ((removed.card : ℤ) ≤ ∑ cluster : M.data.ExactLayerCluster layer,
        M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster) ∧
      1 ≤ B ∧
      (∀ (d : ℕ) (velocity : M.data.incidence.Edge → Velocity d) (V : ℝ),
        0 ≤ V → (∀ edge : M.data.incidence.Edge, ‖velocity edge‖ ≤ V) →
        (∀ atom : M.data.incidence.Atom,
          ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
            ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
        (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
          velocity ((presentations atom).bottomEdgeAtSlot slot) =
            velocity ((presentations atom).topEdgeAtSlot slot)) →
        let v := cutVelocity M.data M.wellFormed layer velocity (fun _ => 0)
        (∏ atom ∈ M.data.layers.atomsAt layer,
          (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
            velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
          (1 + 2 * V) ^ removed.card * B *
            Real.exp (c * (1 + 8 * (parameters.recollisionCap : ℝ)) *
              ((∑ edge ∈ output.incidence.bottomEndEdges.filter (fun edge =>
                  ∃ atom, output.incidence.EdgeAtAtomOnSide atom .bottom edge),
                ‖v edge‖ ^ (4 / 3 : ℝ)) +
                ∑ edge ∈ output.incidence.topEndEdges.filter (fun edge =>
                  ∃ atom, output.incidence.EdgeAtAtomOnSide atom .top edge),
                  ‖v edge‖ ^ (4 / 3 : ℝ)))) ∧
      ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
        ((parameters.clusterCap layer.1 ^ 2 * (1 + parameters.recollisionCap) +
          parameters.clusterCap layer.1 : ℕ) : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
        ∀ omitted : Finset output.incidence.Atom,
          ENNReal.ofReal B *
              volume (ActualProjectedClockDomain.projectedDomain output.layers tau omitted) ≤
            ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ (M.data.layers.atomsAt layer).card *
              L ^ ((K + 1) * (omitted.card : ℝ))) := by
  let output := M.data.layerCutMoleculeData M.wellFormed layer
  let outputWellFormed := M.data.layerCutMoleculeData_wellFormed M.wellFormed layer
  let soleLayer := M.data.layerCutSoleLayer layer
  let family := ActualLayerVelocityTransport.presentationFamily
    M.data M.wellFormed layer presentations
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  have cOne : 1 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have rankBound (cluster : M.data.ExactLayerCluster layer) :
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
        (parameters.recollisionCap : ℤ) := (clauseA.2.2 cluster).2
  have inputs := ActualLayerFeedbackInputs.actual_layer_feedback_inputs
    M.data M.wellFormed layer clauseC parameters.recollisionCap rankBound
  obtain ⟨removed, _cOnly, count, _oRetained, _budget, _outputWellFormed, _forest,
      pieces, _cover, _disjoint, geometry, _rawClock, B, _formula, bOne,
      velocityBound, clockBound⟩ :=
    ActualFeedbackRawClockWitness.exists_feedback_raw_clock_witness
      output outputWellFormed soleLayer inputs.2.1 inputs.2.2.1 family
        parameters.recollisionCap inputs.2.2.2.1 tau
  have outputCount : output.incidence.atomCount = (M.data.layers.atomsAt layer).card := by
    change Fintype.card ↥(M.data.layers.atomsAt layer) = (M.data.layers.atomsAt layer).card
    exact Fintype.card_coe _
  refine ⟨removed, B, count.trans_eq inputs.2.2.2.2, bOne, ?_, ?_⟩
  · intro d velocity V vNonnegative speedBound localEnergy oCopy
    let v := cutVelocity M.data M.wellFormed layer velocity (fun _ => 0)
    have transported := ActualLayerVelocityTransport.local_energy_O_copy_and_original_product
      M.data M.wellFormed layer presentations velocity (fun _ => 0) localEnergy oCopy
    have targetSpeed (edge : output.incidence.Edge) : ‖v edge‖ ≤ V := by
      obtain ⟨original, rfl⟩ := (M.data.layerCutEdgeEquivIdentity layer).surjective edge
      cases original with
      | inl retained =>
          simpa only [v, cutVelocity, Equiv.symm_apply_apply] using speedBound retained.1
      | inr empty =>
          simpa only [v, cutVelocity, Equiv.symm_apply_apply, norm_zero] using vNonnegative
    have estimate := velocityBound d v V vNonnegative targetSpeed
      transported.1 transported.2.1
    dsimp only at estimate ⊢
    rw [transported.2.2.1] at estimate
    exact estimate
  · intro L K oneLeL kNonnegative localCap inverseWidth omitted
    have blockCount : ∀ entry ∈ pieces, (entry.2.card : ℝ) ≤ L ^ K := by
      intro entry member
      exact ActualFeedbackBlockComponent.card_actual_layer_feedback_block_le_real_power
        M parameters layer clauseA clauseC (Finset.univ \ removed) entry
          (geometry entry member).1 L K localCap
    have nativeBound := (clockBound L K oneLeL kNonnegative blockCount inverseWidth).1
    have whole := ActualPointwiseWholeClock.whole_projected_clock_bound_of_pointwise_native
      output outputWellFormed removed tau B c cOne L K oneLeL kNonnegative inverseWidth nativeBound
    have estimate := whole omitted
    exact estimate.trans_eq (congrArg (fun n : ℕ => ENNReal.ofReal
      ((c * (tau.1 : ℝ)) ^ n * L ^ ((K + 1) * (omitted.card : ℝ)))) outputCount)

end

end Boltzmann.Molecule.ActualLayerLocalCapPrefactor
