module

public import Boltzmann.Molecule.ActualNamedAngularProduct
public import Boltzmann.Molecule.ActualUnweightedJointMeasurable
public import Boltzmann.Molecule.ActualUnweightedFluxDomination

/-!
# The same mixed retained word with actual named normals outermost

Joint bare-observable measurability of the existing unweighted word supplies
Tonelli internally. Only independent angular coordinates are regrouped into
their actual terminal-named normals, signed clocks and partner velocities.
The actual original-source domination keeps its SAME choices and incoming
witnesses, complete Q, current native kernels and original epsilon factor.
No measurability of an abstract remainder or new source law is assumed.

This is an integral input toward (9.74), not a support/Y or volume estimate,
an identification of chronological paper R, or arbitrary-tree coverage.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedNormalFirstDomination

open Classical MeasureTheory
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedSelectedTerminalMap ActualMixedUnweightedTrace
open ActualNormalThreeAngularChart ActualTerminalNamedAngularSource
open ActualNamedAngularProduct ActualUnweightedJointMeasurable
open ActualUnweightedFluxDomination
open scoped ENNReal BigOperators

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- The complete observable may depend jointly on the actual named angles
and final scalar/state observation. Its measurable retained-word integrand
is proved internally, before regrouping only the independent angular law. -/
theorem lintegral_named_unweighted_eq_normal_first
    (selection : Selection tree) (choices : Choices selection)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (H : (↥(selectedTerminalComponents selection) → AngularVariables d) ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence) → ℝ≥0∞)
    (hH : Measurable H) :
    (∫⁻ named, normalizedUnweightedTracePairing selection choices full d epsilon
        ((terminalCoordinates selection d).symm named) (fun obs => H (named, obs))
      ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) => angularMeasure d)) =
      ∫⁻ omega, ∫⁻ time, ∫⁻ velocity,
        normalizedUnweightedTracePairing selection choices full d epsilon
          ((terminalCoordinates selection d).symm
            (fun terminal => (time terminal, (omega terminal, velocity terminal))))
          (fun obs => H
            ((fun terminal => (time terminal, (omega terminal, velocity terminal))), obs))
          ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
            (volume : Measure (Velocity d)))
          ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
            (volume : Measure ℝ))
          ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
            HardSphere.collisionSphereMeasure d) := by
  exact lintegral_namedAngularProduct selection d
    (fun named => normalizedUnweightedTracePairing selection choices full d epsilon
      ((terminalCoordinates selection d).symm named) (fun obs => H (named, obs)))
    (measurable_named_unweighted_trace selection choices full d epsilon hH)

private theorem measurable_originalProduct (atoms : Finset data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (epsilon : ℝ) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      ∏ atom ∈ atoms, definition73IncomingFlux epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1)) := by
  apply Finset.measurable_prod
  intro atom _
  have measurableFlux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  exact measurableFlux.comp
    (((measurable_pi_apply atom).comp measurable_snd).prodMk
      ((presentations atom).measurable_incomingPhasePair.comp measurable_fst))

/-- Genuine original normalized-source domination with normals outermost.
The SAME choices and incoming witnesses precede all analytic inputs. Every
current kept kernel remains in its native order, and the complete original
Q is multiplied only by the physical selected product and regular indicator. -/
theorem exists_original_le_normal_first_unweighted_physicalFlux
    (selection : Selection tree) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices selection) (orientations : Orientations selection),
      IncomingWitness selection choices orientations ∧
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
          ∫⁻ omega, ∫⁻ time, ∫⁻ velocity,
            normalizedUnweightedTracePairing selection choices full d epsilon
              ((terminalCoordinates selection d).symm
                (fun terminal => (time terminal, (omega terminal, velocity terminal))))
              (fun obs => (∏ atom ∈ selectedOriginalAtoms selection,
                  definition73IncomingFlux epsilon
                    (obs.2.2 atom, (presentations atom).incomingPhasePair obs.2.1)) *
                ({state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
                  ∀ atom : data.incidence.Atom, state ∈
                    (presentations atom).definition73RegularContactStateSet epsilon}.indicator Q)
                  obs.2)
            ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
              (volume : Measure (Velocity d)))
            ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
              (volume : Measure ℝ))
            ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
              HardSphere.collisionSphereMeasure d) := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_original_le_terminal_unweighted_physicalFlux selection full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he Q hQ
  let Raw := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let physicalProduct : Raw → ℝ≥0∞ := fun state =>
    ∏ atom ∈ selectedOriginalAtoms selection, definition73IncomingFlux epsilon
      (state.2 atom, (presentations atom).incomingPhasePair state.1)
  let regular : Set Raw := {state | ∀ atom : data.incidence.Atom,
    state ∈ (presentations atom).definition73RegularContactStateSet epsilon}
  have hProduct : Measurable physicalProduct :=
    measurable_originalProduct (selectedOriginalAtoms selection) presentations d epsilon
  have hRegular : MeasurableSet regular := by
    simp only [regular, Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (presentations atom).measurableSet_definition73RegularContactStateSet epsilon
  let W : ℝ≥0∞ × Raw → ℝ≥0∞ := fun obs =>
    physicalProduct obs.2 * (regular.indicator Q) obs.2
  have hW : Measurable W :=
    (hProduct.comp measurable_snd).mul ((hQ.indicator hRegular).comp measurable_snd)
  have regroup := lintegral_named_unweighted_eq_normal_first
    selection choices full d epsilon
    (fun point : (↥(selectedTerminalComponents selection) → AngularVariables d) ×
      (ℝ≥0∞ × Raw) => W point.2) (hW.comp measurable_snd)
  exact (law d hd epsilon he Q hQ).trans_eq regroup

end

end Boltzmann.Molecule.ActualMixedNormalFirstDomination
