module

public import Boltzmann.Molecule.ActualMixedParameterGraphMajorant
public import Boltzmann.Molecule.ActualMixedNormalFirstDomination

/-!
# Keep the actual parameter graph when fixing normals first

The actual source graph domination is regrouped using the existing
terminal-named angular chart and proved bare-trace joint measurability.
The graph depends on the SAME entire named tuple and final original state.
Only independent angular variables move: no native kernel or supremum does.
This is the fixed-normal integral consumer needed for the existing Y bound.
It does not supply terminal F identification or a new velocity-image theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedNormalFirstGraph

open Classical MeasureTheory
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedSelectedTerminalMap ActualMixedUnweightedTrace
open ActualNormalThreeAngularChart ActualTerminalNamedAngularSource
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualMixedNormalFirstDomination
open scoped ENNReal BigOperators

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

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

/-- Actual graph-supported original-source domination in the paper's
normal/time/partner order. No graph support or measurable remainder is a
premise; both follow from the existing actual joint law and native word. -/
theorem exists_original_le_normal_first_physicalFlux_graph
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
                if (parameterProjection selection d
                    ((terminalCoordinates selection d).symm
                      (fun terminal => (time terminal, (omega terminal, velocity terminal)))),
                    obs.2) ∈
                  readbackGraph selection choices orientations full d epsilon presentations
                then Q obs.2 else 0)
            ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
              (volume : Measure (Velocity d)))
            ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
              (volume : Measure ℝ))
            ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
              HardSphere.collisionSphereMeasure d) := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_original_le_unweighted_physicalFlux_graph selection full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he Q hQ
  let Raw := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Named := ↥(selectedTerminalComponents selection) → AngularVariables d
  let Obs := ℝ≥0∞ × Raw
  let physicalProduct : Raw → ℝ≥0∞ := fun state =>
    ∏ atom ∈ selectedOriginalAtoms selection, definition73IncomingFlux epsilon
      (state.2 atom, (presentations atom).incomingPhasePair state.1)
  let graph := readbackGraph selection choices orientations full d epsilon presentations
  let good : Set (Named × Obs) := {point |
    (parameterProjection selection d ((terminalCoordinates selection d).symm point.1),
      point.2.2) ∈ graph}
  have hGood : MeasurableSet good :=
    (measurableSet_readbackGraph selection choices orientations full d epsilon presentations).preimage
      (((measurable_parameterProjection selection d).comp
        ((terminalCoordinates selection d).symm.measurable.comp measurable_fst)).prodMk
          measurable_snd.snd)
  let H : Named × Obs → ℝ≥0∞ := fun point =>
    physicalProduct point.2.2 * good.indicator (fun z => Q z.2.2) point
  have hH : Measurable H :=
    ((measurable_originalProduct (selectedOriginalAtoms selection) presentations d epsilon).comp
      measurable_snd.snd).mul ((hQ.comp measurable_snd.snd).indicator hGood)
  have renamed := lintegral_selectedAngleMeasure_eq_terminal selection d
    (fun theta => normalizedUnweightedTracePairing selection choices full d epsilon theta
      (fun obs => physicalProduct obs.2 *
        if (parameterProjection selection d theta, obs.2) ∈ graph then Q obs.2 else 0))
  have regroup := lintegral_named_unweighted_eq_normal_first
    selection choices full d epsilon H hH
  have result := (law d hd epsilon he Q hQ).trans_eq (renamed.trans
    (by simpa only [H, good, Set.indicator_apply, Set.mem_ofPred_eq] using regroup))
  simpa only [H, good, physicalProduct, graph, Set.indicator_apply, Set.mem_ofPred_eq] using result

end

end Boltzmann.Molecule.ActualMixedNormalFirstGraph
