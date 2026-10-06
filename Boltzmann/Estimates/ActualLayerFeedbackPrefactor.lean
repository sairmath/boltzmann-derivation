module

public import Boltzmann.Estimates.ActualFeedbackWholeClock
public import Boltzmann.Molecule.ActualLayerFeedbackInputs
public import Boltzmann.Estimates.ActualLayerVelocityTransport

/-!
# The common feedback prefactor on each actual original layer

Locked arXiv:2408.07818v3, printed93--94, Proposition9.8 Part4.
Apply the constructive single-layer common-prefactor theorem to the actual
temporal cut. Its well-formedness, physical single-layer property, auxiliary
forest and recollision bounds come from the original layer hypotheses.
The complete cluster equivalence gives the ORIGINAL total removal budget.

The ordered presentation is constructed from the original four ports. The
same cutVelocity map retains all original incident velocities; zero values
on synthetic empty slots are used only to inherit the original global speed
cutoff. Such slots never enter the incoming factors or incident-end energy.
All empty components remain present in the actual temporal piece.

The SAME removed set and B precede dimensions, original velocities, cutoff,
real clock-loss parameters and native omitted sets. The incoming product is
the literal ORIGINAL atomsAt-layer product, and the clock domain is the
entire actual layer-cut projected domain, with its original physical window.
No target presentation, local energy, product alignment, qualification or
feedback law is supplied. Original energy and O-copying are the only such
velocity inputs. This is a per-layer consumer, not the multilayer product
or final original-end Gaussian estimate.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerFeedbackPrefactor

open Classical MeasureTheory
open ActualLayerCutEnergyFrontier (cutVelocity)
open scoped ENNReal BigOperators

noncomputable section

/-- One actual layer feedback set and B work before every original velocity
assignment and every native layer-clock projection, with the exact original
cluster-rank budget and original selected-atom incoming product. -/
theorem exists_actual_layer_feedback_prefactor
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (auxiliaryForest : data.ExactLayerClusterGraphIsForest wellFormed layer)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (rho : ℕ)
    (rankBound : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber wellFormed layer cluster ≤ (rho : ℤ))
    (tau : PositiveLayerWidth) :
    let output := data.layerCutMoleculeData wellFormed layer
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    ∃ removed : Finset output.incidence.Atom, ∃ B : ℝ,
      ((removed.card : ℤ) ≤ ∑ cluster : data.ExactLayerCluster layer,
        data.exactLayerClusterRecollisionNumber wellFormed layer cluster) ∧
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
        let v := cutVelocity data wellFormed layer velocity (fun _ => 0)
        (∏ atom ∈ data.layers.atomsAt layer,
          (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
            velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
          (1 + 2 * V) ^ removed.card * B *
            Real.exp (c * (1 + 8 * (rho : ℝ)) *
              ((∑ edge ∈ output.incidence.bottomEndEdges.filter (fun edge =>
                  ∃ atom, output.incidence.EdgeAtAtomOnSide atom .bottom edge),
                ‖v edge‖ ^ (4 / 3 : ℝ)) +
                ∑ edge ∈ output.incidence.topEndEdges.filter (fun edge =>
                  ∃ atom, output.incidence.EdgeAtAtomOnSide atom .top edge),
                  ‖v edge‖ ^ (4 / 3 : ℝ)))) ∧
      ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
        ((data.layers.atomsAt layer).card : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
        ∀ omitted : Finset output.incidence.Atom,
          ENNReal.ofReal B *
              volume (ActualProjectedClockDomain.projectedDomain output.layers tau omitted) ≤
            ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ (data.layers.atomsAt layer).card *
              L ^ ((K + 1) * (omitted.card : ℝ))) := by
  let output := data.layerCutMoleculeData wellFormed layer
  let outputWellFormed := data.layerCutMoleculeData_wellFormed wellFormed layer
  let soleLayer := data.layerCutSoleLayer layer
  let family := ActualLayerVelocityTransport.presentationFamily data wellFormed layer presentations
  have inputs := ActualLayerFeedbackInputs.actual_layer_feedback_inputs
    data wellFormed layer auxiliaryForest rho rankBound
  obtain ⟨removed, B, count, bOne, velocityBound, clockBound⟩ :=
    ActualFeedbackWholeClock.exists_feedback_whole_clock_prefactor
      output outputWellFormed soleLayer inputs.2.1 inputs.2.2.1 family rho
        inputs.2.2.2.1 tau
  have outputCount : output.incidence.atomCount = (data.layers.atomsAt layer).card := by
    change Fintype.card ↥(data.layers.atomsAt layer) = (data.layers.atomsAt layer).card
    exact Fintype.card_coe _
  refine ⟨removed, B, ?_, bOne, ?_, ?_⟩
  · exact count.trans_eq inputs.2.2.2.2
  · intro d velocity V vNonnegative speedBound localEnergy oCopy
    let v := cutVelocity data wellFormed layer velocity (fun _ => 0)
    have transported := ActualLayerVelocityTransport.local_energy_O_copy_and_original_product
      data wellFormed layer presentations velocity (fun _ => 0) localEnergy oCopy
    have targetSpeed (edge : output.incidence.Edge) : ‖v edge‖ ≤ V := by
      obtain ⟨original, rfl⟩ := (data.layerCutEdgeEquivIdentity layer).surjective edge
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
  · intro L K oneLeL kNonnegative countBound inverseWidth omitted
    have targetCount : (output.incidence.atomCount : ℝ) ≤ L ^ K := by
      simpa only [outputCount] using countBound
    simpa only [outputCount] using
      clockBound L K oneLeL kNonnegative targetCount inverseWidth omitted

end

end Boltzmann.Molecule.ActualLayerFeedbackPrefactor
