module

public import Boltzmann.Molecule.ActualSelectedSpineParameterObservation
public import Boltzmann.Molecule.ActualSelectedSpineDensityMajorant

/-!
# Keep the actual selected parameter graph when removing densities

The finite joint observation reads selected clocks and partner velocities
from the SAME original state. Insert its literal graph together with the
source flux-bound good set BEFORE removing the selected density. The final
unweighted trace retains that graph. In particular this is not a restriction
of the already enlarged C835 trace using a weighted almost-everywhere fact.

This is the graph-preserving consumer required before the original clock
projection and simultaneous selected velocity image in (9.72)--(9.74).
It does not supply the remaining canonical same-side F-slot identification,
terminal classification or local native operator estimates.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineGraphMajorant

open Classical MeasureTheory
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualSelectedSpineFluxWeight ActualSelectedSpineFluxObservation
open ActualSelectedSpineDensityMajorant ActualSelectedSpineParameterReader
open ActualSelectedSpineParameterObservation
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

/-- Original regular contact, the literal clock/partner graph and the
same selected original flux product. Nothing about membership in a chosen
velocity image or projected time domain is assumed in this event. -/
def readbackGraph (mask : Mask spine) (orientations : Orientations mask) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Set (Parameters mask d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence)) :=
  {point | (∀ atom : data.incidence.Atom, point.2.2 ∈
      (presentations atom).definition73RegularContactStateSet epsilon) ∧
    point.1 = parameterReader mask orientations d point.2.2 ∧
    point.2.1 = selectedFlux mask d epsilon point.2.2}

theorem measurableSet_readbackGraph (mask : Mask spine)
    (orientations : Orientations mask) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    MeasurableSet (readbackGraph mask orientations d presentations epsilon) := by
  have regular : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
        ∀ atom : data.incidence.Atom, state ∈
          (presentations atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (presentations atom).measurableSet_definition73RegularContactStateSet epsilon
  exact (regular.preimage measurable_snd.snd).inter
    ((measurableSet_eq_fun measurable_fst
      ((measurable_parameterReader mask d orientations).comp measurable_snd.snd)).inter
      (measurableSet_eq_fun measurable_snd.fst
        ((measurable_selectedFlux mask d epsilon).comp measurable_snd.snd)))

/-- Remove the selected product on its own original source, retaining the
PROVED joint clock/partner graph inside every unweighted angular trace.
Choices precede all analytic inputs. No graph-support hypothesis is added. -/
theorem exists_graph_majorant_of_source_flux_bound
    (mask : Mask spine) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ (P H : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      Measurable P → Measurable H →
      (∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon,
        selectedFlux mask d epsilon state * P state ≤ H state) →
      (∫⁻ state, P state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
          ∫⁻ theta, unweightedTracePairing mask choices full d epsilon theta
            (fun obs => if (parameterProjection mask d theta, obs) ∈
              readbackGraph mask orientations d presentations epsilon then H obs.2 else 0)
            ∂selectedAngleMeasure mask d := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_lintegral_original_eq_parameter_observation mask full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he P H hP hH bound
  let Obs := ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence
  let good : Set (Parameters mask d × Obs) :=
    {point | point ∈ readbackGraph mask orientations d presentations epsilon ∧
      point.2.1 * P point.2.2 ≤ H point.2.2}
  have hgood : MeasurableSet good :=
    (measurableSet_readbackGraph mask orientations d presentations epsilon).inter
        (measurableSet_le (measurable_snd.fst.mul (hP.comp measurable_snd.snd))
          (hH.comp measurable_snd.snd))
  let W : Parameters mask d × Obs → ℝ≥0∞ :=
    good.indicator (fun point => P point.2.2)
  have hW : Measurable W := (hP.comp measurable_snd.snd).indicator hgood
  have sourceEqual : (∫⁻ state, P state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, W (parameterReader mask orientations d state,
        (selectedFlux mask d epsilon state, state))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    apply lintegral_congr_ae
    filter_upwards [bound, schedule.ae_definition73ScheduledRegularJointMeasure_contact
      wf.linePathWellFormed presentations epsilon] with state hs regular
    have member : (parameterReader mask orientations d state,
        (selectedFlux mask d epsilon state, state)) ∈ good :=
      ⟨⟨regular, rfl, rfl⟩, hs⟩
    exact (Set.indicator_of_mem member
      (fun point : Parameters mask d × Obs => P point.2.2)).symm
  have domination (theta : Angles mask d) (obs : Obs) :
      obs.1 * W (parameterProjection mask d theta, obs) ≤
        if (parameterProjection mask d theta, obs) ∈
            readbackGraph mask orientations d presentations epsilon
          then H obs.2 else 0 := by
    by_cases same : (parameterProjection mask d theta, obs) ∈
        readbackGraph mask orientations d presentations epsilon
    · by_cases hb : obs.1 * P obs.2 ≤ H obs.2
      · simp only [W, Set.indicator_apply, good, Set.mem_ofPred_eq, same, hb,
          and_self, ite_true]
      · simp only [W, Set.indicator_apply, good, Set.mem_ofPred_eq, same, hb,
          and_false, ite_false, ite_true, mul_zero, zero_le]
    · simp only [W, Set.indicator_apply, good, Set.mem_ofPred_eq, same, false_and,
        ite_false, mul_zero, le_refl]
  calc
    _ = ∫⁻ state, W (parameterReader mask orientations d state,
        (selectedFlux mask d epsilon state, state))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := sourceEqual
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
        ∫⁻ theta, fluxTracePairing mask choices full d epsilon theta
          (fun obs => W (parameterProjection mask d theta, obs))
          ∂selectedAngleMeasure mask d := law d hd epsilon he W hW
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
        ∫⁻ theta, unweightedTracePairing mask choices full d epsilon theta
          (fun obs => obs.1 * W (parameterProjection mask d theta, obs))
          ∂selectedAngleMeasure mask d := by
      apply congrArg (fun value : ℝ≥0∞ =>
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask * value)
      apply lintegral_congr
      intro theta
      exact fluxTracePairing_eq_unweightedTracePairing mask d epsilon full choices theta _
        (hW.comp (measurable_const.prodMk measurable_id))
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono (fun theta =>
      unweightedTracePairing_mono mask d epsilon full choices theta _ _ (domination theta)))

end

end Boltzmann.Molecule.ActualSelectedSpineGraphMajorant
