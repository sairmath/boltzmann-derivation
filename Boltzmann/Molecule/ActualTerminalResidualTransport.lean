module

public import Boltzmann.Molecule.FiniteTailResidualTransport
public import Boltzmann.Molecule.ActualTerminalStepTransport

/-!
# Actual complete-tree residual transport on measurable strict events

For the original common profile limit in Proposition 8.18, apply the proved
finite reverse substitution argument to the exact treeConsumedMask complement.
The original bottom tuple, actual causal decoder, remaining ordered branches
and all signed clocks are unchanged. The original radial Jacobian contains
one factor for every original atom, even when both O branches are consumed.

The actual scheduled step laws apply on successive exact image events.
C1964 supplies their causal rows and weights; C1965 supplies the actual
local transport. The scalar-one C1961 chart returns the full weighted map
to original complementary volume. No source, radial law, injectivity,
causality or contact identity is an additional caller premise.

This retains every dimension, real epsilon, empty schedule and fixed/empty
end. It proves an event-level residual transport, not a native contact
source identity, profile limit or completed Proposition 8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalResidualTransport

open Classical MeasureTheory Set
open ActualTerminalResidualImage ActualTerminalScheduleCoordinates
open ActualTerminalResidualRows ActualTerminalStepTransport FiniteTailResidualTransport
open WeightedResidualEventComposition ActualProfileCutTree ActualTerminalSourceRecovery
open MaskedOverlapLocalDisintegration ConsumedBranchLocalCompression
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}

private instance block_standardBorel (mask : Finset Bool) :
    StandardBorelSpace (CompressedOutput d mask) := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  change StandardBorelSpace ((Remaining mask → PhasePoint d) × ℝ)
  infer_instance

/-- The exact tree-complement residual transports the complete original
radial Jacobian on every measurable subevent of its strict stratum. All
local laws, causal rows and strict injectivity are supplied by actual proofs. -/
theorem map_reducedResidual_radialJacobian_event
    (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (event : Set (TreeResidual tree presentations d))
    (measurableEvent : MeasurableSet event)
    (strict : event ⊆ strictStratum tree schedule presentations bottom) :
    Measure.map (reducedResidual tree schedule presentations epsilon bottom)
        (((volume : Measure (TreeResidual tree presentations d)).restrict event).withDensity
          (fun coordinates =>
            definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations bottom
              (decodedOutputs tree schedule presentations bottom coordinates))) =
      volume.restrict
        (reducedResidual tree schedule presentations epsilon bottom '' event) := by
  let E : Fin data.incidence.atomCount → Type := fun i =>
    CompressedOutput d (treeBranchesAtIndex tree schedule presentations i)
  let chart := scheduleMeasurableEquiv tree schedule presentations d
  let F : (∀ i, E i) → (∀ i, E i) :=
    scheduledReducedResidual tree schedule presentations epsilon bottom
  let weights : Fin data.incidence.atomCount → (∀ i, E i) → ℝ≥0∞ := fun i blocks =>
    scheduledRadialWeight tree schedule presentations bottom blocks i
  let W : (∀ i, E i) → ℝ≥0∞ := fun blocks =>
    ∏ i : Fin data.incidence.atomCount, weights i blocks
  let J : TreeResidual tree presentations d → ℝ≥0∞ := fun coordinates =>
    definition73FixedBottomRadialJacobianProduct wf.linePathWellFormed presentations bottom
      (decodedOutputs tree schedule presentations bottom coordinates)
  have measurableF : Measurable F :=
    (measurable_scheduledReducedResidual tree schedule presentations epsilon).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d data.incidence × (∀ i, E i) =>
        scheduledReducedResidual tree schedule presentations epsilon input.1 input.2)
      (f := fun blocks : ∀ i, E i => (bottom, blocks))
      (measurable_const.prodMk measurable_id)
  have measurableWeights : ∀ i, Measurable (weights i) := by
    intro i
    exact (measurable_scheduledRadialWeight tree schedule presentations i).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d data.incidence × (∀ i, E i) =>
        scheduledRadialWeight tree schedule presentations input.1 input.2 i)
      (f := fun blocks : ∀ i, E i => (bottom, blocks))
      (measurable_const.prodMk measurable_id)
  have causal : ∀ (first second : ∀ i, E i) (i : Fin data.incidence.atomCount),
      (∀ j : Fin data.incidence.atomCount, j.val ≤ i.val → first j = second j) →
        F first i = F second i := by
    intro first second i agree
    exact scheduledReducedResidual_eq_of_agree_through
      tree schedule presentations epsilon bottom first second i agree
  have weightPrefix : ∀ (i : Fin data.incidence.atomCount) (first second : ∀ j, E j),
      (∀ j : Fin data.incidence.atomCount, j.val ≤ i.val → first j = second j) →
        weights i first = weights i second := by
    intro i first second agree
    exact scheduledRadialWeight_eq_of_agree_through
      tree schedule presentations bottom first second i agree
  have measurableScheduled : MeasurableSet (chart '' event) :=
    chart.measurableSet_image.mpr measurableEvent
  have strictScheduled : ∀ blocks ∈ chart '' event,
      chart.symm blocks ∈ strictStratum tree schedule presentations bottom := by
    rintro _ ⟨coordinates, member, rfl⟩
    rw [chart.symm_apply_apply]
    exact strict member
  have injectiveF : Set.InjOn F (chart '' event) := by
    intro first firstEvent second secondEvent equal
    apply chart.symm.injective
    apply injOn_reducedResidual tree schedule presentations epsilon bottom
      (strictScheduled first firstEvent) (strictScheduled second secondEvent)
    exact chart.injective equal
  have scheduledLaw : Measure.map F
      (((volume : Measure (∀ i, E i)).restrict (chart '' event)).withDensity W) =
        volume.restrict (F '' (chart '' event)) :=
    (measurable_images_and_map_full_weight (volume : Measure (∀ i, E i)) F
      (chart '' event) measurableScheduled causal measurableF injectiveF weights
      measurableWeights weightPrefix (fun i =>
        map_scheduledStep_tailResidual_image tree schedule presentations epsilon bottom
          i (chart '' event) measurableScheduled strictScheduled)).2
  have density : (fun blocks : ∀ i, E i => J (chart.symm blocks)) = W := by
    funext blocks
    exact radialJacobianProduct_eq_prod_scheduledRadialWeight
      tree schedule presentations bottom blocks
  have originalDensity : J = fun coordinates => W (chart coordinates) := by
    funext coordinates
    have same := congrFun density (chart coordinates)
    simpa only [chart.symm_apply_apply] using same
  have measurableW : Measurable W :=
    Finset.measurable_prod _ (fun i _ => measurableWeights i)
  have measurableJ : Measurable J := by
    rw [originalDensity]
    exact measurableW.comp chart.measurable
  have preserving : MeasurePreserving chart
      (volume : Measure (TreeResidual tree presentations d))
      (volume : Measure (∀ i, E i)) :=
    measurePreserving_scheduleMeasurableEquiv tree schedule presentations d
  have forward : Measure.map chart
      (((volume : Measure (TreeResidual tree presentations d)).restrict event).withDensity J) =
      ((volume : Measure (∀ i, E i)).restrict (chart '' event)).withDensity W := by
    have law := map_equiv_restrict_withDensity
      (volume : Measure (TreeResidual tree presentations d))
      (volume : Measure (∀ i, E i)) chart preserving event J measurableJ
    rw [density] at law
    exact law
  have backward : Measure.map chart.symm
      ((volume : Measure (∀ i, E i)).restrict (F '' (chart '' event))) =
      volume.restrict (chart.symm '' (F '' (chart '' event))) := by
    have law := chart.symm.restrict_map (volume : Measure (∀ i, E i))
      (chart.symm '' (F '' (chart '' event)))
    rw [chart.symm.injective.preimage_image,
      (MeasurePreserving.symm chart preserving).map_eq] at law
    exact law.symm
  have conjugate : (fun coordinates => chart.symm (F (chart coordinates))) =
      reducedResidual tree schedule presentations epsilon bottom := by
    funext coordinates
    change chart.symm (chart (reducedResidual tree schedule presentations epsilon bottom
      (chart.symm (chart coordinates)))) = _
    simp only [chart.symm_apply_apply]
  change Measure.map (reducedResidual tree schedule presentations epsilon bottom)
    (((volume : Measure (TreeResidual tree presentations d)).restrict event).withDensity J) = _
  calc
    _ = Measure.map chart.symm (Measure.map F (Measure.map chart
        (((volume : Measure (TreeResidual tree presentations d)).restrict event).withDensity J))) := by
      rw [Measure.map_map measurableF chart.measurable,
        Measure.map_map chart.symm.measurable (measurableF.comp chart.measurable)]
      change Measure.map (reducedResidual tree schedule presentations epsilon bottom) _ =
        Measure.map (fun coordinates => chart.symm (F (chart coordinates))) _
      rw [conjugate]
    _ = Measure.map chart.symm
        ((volume : Measure (∀ i, E i)).restrict (F '' (chart '' event))) := by
      rw [forward, scheduledLaw]
    _ = volume.restrict (chart.symm '' (F '' (chart '' event))) := backward
    _ = _ := by
      rw [Set.image_image, Set.image_image]
      change volume.restrict ((fun coordinates => chart.symm (F (chart coordinates))) '' event) = _
      rw [conjugate]

end

end Boltzmann.Molecule.ActualTerminalResidualTransport
