module

public import Boltzmann.Estimates.Prop1217ActualIntermediateNativeDecoder

/-!
# Exact actual original source as restricted intermediate phase volume

The actual intermediate joint source and its zero-or-unit fibers give a
literal measurable validity set in original line-phase space. The complete
original regular joint measure is exactly that restricted native volume
mapped by the measurable state decoder. Conversely its actual original
frontier marginal is exactly the SAME restricted volume.

Both inverse identities hold at every genuine state/valid frontier. All
original fixed coordinates, bottom labels and signed clocks remain in the
decoder. This identifies the true phase-volume input for the remaining
cut-tail comparison; it does not identify an arbitrary ALL-fixed fiber or
the required canonical fixed-tail source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open IntermediateRegularSource
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The complete actual original source is a measurable exact image of
native line-phase volume restricted to its genuine intermediate validity
set. The actual frontier is its inverse, preserving the whole raw state. -/
theorem q1217_actual_frontier_source_volume
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (start : ℕ) (hstart : start ≤ M.atomCount) :
    let source := intermediateRegularStateKernel (d := d) schedule hpath p epsilon start hstart
    let valid := {live : Definition73LinePhaseConfiguration d M | source live Set.univ = 1}
    let frontier := fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      fun line => state.1 (schedule.definition73ScheduledFrontierEdges hpath p start hstart line)
    MeasurableSet valid ∧
    ∃ decode : Definition73LinePhaseConfiguration d M →
        Definition73AllEdgeRealAssociatedVariables d M,
      Measurable decode ∧
      schedule.definition73ScheduledRegularJointMeasure p epsilon =
        ((volume : Measure (Definition73LinePhaseConfiguration d M)).restrict valid).map decode ∧
      (schedule.definition73ScheduledRegularJointMeasure p epsilon).map frontier =
        (volume : Measure (Definition73LinePhaseConfiguration d M)).restrict valid ∧
      (∀ state, (∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) →
        decode (frontier state) = state) ∧
      ∀ live ∈ valid,
        (∀ atom, decode live ∈ (p atom).definition73RegularContactStateSet epsilon) ∧
        frontier (decode live) = live := by
  intro source valid frontier
  have hvalid : MeasurableSet valid :=
    measurableSet_eq_fun (source.measurable_coe MeasurableSet.univ) measurable_const
  have hfrontier : Measurable frontier := by fun_prop
  obtain ⟨decode, hdecode, fibers, recover, genuine⟩ :=
    q1217_actual_intermediate_native_decoder schedule hpath p he start hstart
  letI := isSFiniteKernel_intermediateRegularStateKernel (d := d)
    schedule hpath p epsilon start hstart
  letI : SigmaFinite (volume : Measure (Definition73LinePhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have image : schedule.definition73ScheduledRegularJointMeasure p epsilon =
      ((volume : Measure (Definition73LinePhaseConfiguration d M)).restrict valid).map decode := by
    apply Measure.ext_of_lintegral _
    intro Q hQ
    have htest : Measurable (fun pair : Definition73LinePhaseConfiguration d M ×
        Definition73AllEdgeRealAssociatedVariables d M => Q pair.2) := hQ.comp measurable_snd
    have joint := congrArg (fun mu : Measure (Definition73LinePhaseConfiguration d M ×
        Definition73AllEdgeRealAssociatedVariables d M) => ∫⁻ pair, Q pair.2 ∂mu)
      (regularJointMeasure_frontier_joint_eq_intermediateRegularStateKernel
        schedule hpath p hd he start hstart)
    have hgraph : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        ((fun line => state.1
          (schedule.definition73ScheduledFrontierEdges hpath p start hstart line)), state)) := by
      fun_prop
    rw [lintegral_map htest hgraph, Measure.lintegral_compProd htest]
      at joint
    change (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
      ∫⁻ live, ∫⁻ state, Q state ∂source live at joint
    rw [lintegral_map hQ hdecode]
    refine joint.trans ?_
    rw [← lintegral_indicator hvalid]
    apply lintegral_congr
    intro live
    rw [fibers live]
    by_cases member : live ∈ valid
    · have mass : intermediateRegularStateKernel schedule hpath p epsilon start hstart live Set.univ = 1 :=
        member
      rw [ite_eq_left mass, lintegral_dirac' _ hQ, Set.indicator_of_mem member]
    · have mass : intermediateRegularStateKernel schedule hpath p epsilon start hstart live Set.univ ≠ 1 :=
        member
      rw [ite_eq_right mass, lintegral_zero_measure, Set.indicator_of_notMem member]
  have inverse : (fun live => frontier (decode live)) =ᵐ[
      (volume : Measure (Definition73LinePhaseConfiguration d M)).restrict valid] id := by
    filter_upwards [ae_restrict_mem hvalid] with live member
    exact (genuine live member).2
  have marginal : (schedule.definition73ScheduledRegularJointMeasure p epsilon).map frontier =
      (volume : Measure (Definition73LinePhaseConfiguration d M)).restrict valid := by
    rw [image, Measure.map_map hfrontier hdecode]
    exact (Measure.map_congr inverse).trans Measure.map_id
  exact ⟨hvalid, decode, hdecode, image, marginal, recover, genuine⟩

end

end Boltzmann.HardSphere
