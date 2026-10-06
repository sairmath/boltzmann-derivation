module

public import Boltzmann.Molecule.Definition73FixedStateSeedIndependence
public import Boltzmann.Molecule.Definition75DynamicScheduledRestriction
public import Boltzmann.Molecule.Definition75ConditionalKernelTimeRestriction

/-!
# Proposition 7.5: dynamic fixed-state kernels and the actual bottom boundary

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67. The actual dynamic-lower fixed-state kernel is the
unwindowed compatible scheduled kernel restricted by its final closed
schedule-time domain. Hence its arbitrary unprocessed seeds can be removed
under the existing integrated-top condition, which fullness supplies.

The fixed-state forgetful map retains every literal phase and atom time.
Its pushforward is the actual raw bottom-boundary fiber restricted to the
same closed time domain. The further conditional-coordinate projection is
the existing nonbottom-phase/all-real-time carrier, with the same time
restriction and all bottom phases as supplied parameters.

Fixed-end compatibility is removed only by the explicit integrated-top
bridge. The original fixed phase block remains in every source carrier.
No Markov, finite-mass, or assumed independence premise is introduced, and
no closed time domain is identified with the strict domains (7.5)/(7.12).
These are exact measure bridges, not a global associated distribution or
complete Proposition 7.5 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- Exact seed independence for the actual complete dynamic-lower kernel,
with the same fixed-end parameter and every actual bottom-end phase. The
existing integrated-top condition supplies the compatibility-to-raw bridge. -/
theorem definition75DynamicLowerScheduledFixedStateKernel_apply_eq_of_bottomEndAgreement_of_topEdgesIntegrated
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hintegrated : ∀ atom, (presentations atom).Definition73TopEdgesIntegrated)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    {first second : Definition73FixedPhaseTimeState d M zFixed}
    (hbottom : ∀ bottom : M.BottomEnd,
      first.1.1 bottom.1 = second.1.1 bottom.1) :
    definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed first =
      definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed second := by
  rw [definition75DynamicLowerScheduledFixedStateKernel_apply_eq_restrict_closedTimeDomain
      presentations hpath schedule layers tau tMin epsilon zFixed first,
    definition75DynamicLowerScheduledFixedStateKernel_apply_eq_restrict_closedTimeDomain
      presentations hpath schedule layers tau tMin epsilon zFixed second,
    schedule.definition73ScheduledFixedStateKernel_apply_eq_of_bottomEndAgreement_of_topEdgesIntegrated
      hpath presentations hintegrated epsilon zFixed hbottom]

/-- Fullness derives the actual integrated-top condition at every atom;
the dynamic kernel then depends only on the initial bottom-end phases. -/
theorem definition75DynamicLowerScheduledFixedStateKernel_apply_eq_of_bottomEndAgreement_of_full
    (schedule : M.Definition73AtomLinearization)
    (hfull : M.IsFull) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    {first second : Definition73FixedPhaseTimeState d M zFixed}
    (hbottom : ∀ bottom : M.BottomEnd,
      first.1.1 bottom.1 = second.1.1 bottom.1) :
    definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed first =
      definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed second :=
  schedule.definition75DynamicLowerScheduledFixedStateKernel_apply_eq_of_bottomEndAgreement_of_topEdgesIntegrated
    hpath presentations
    (fun atom ↦ (presentations atom).topEdgesIntegrated_of_full hfull)
    layers tau tMin epsilon zFixed hbottom

/-- Forgetting only the fixed-agreement proof identifies the actual dynamic
fiber with the raw bottom-boundary kernel restricted by the same literal
closed time domain. The boundary is read from the supplied original state. -/
theorem definition75DynamicLowerScheduledFixedStateKernel_map_forget_eq_boundary_restrict_of_topEdgesIntegrated
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hintegrated : ∀ atom, (presentations atom).Definition73TopEdgesIntegrated)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    (definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed state).map
      definition73ForgetFixedPhaseTimeState =
      (schedule.definition73RawBottomBoundaryKernel presentations epsilon
        (definition73BottomEndPhaseRestriction state.1.1)).restrict
          (Prod.snd ⁻¹' definition75ClosedScheduleTimeDomain schedule layers tau tMin :
            Set (Definition73AllEdgeRealAssociatedVariables d M)) := by
  have htime : MeasurableSet
      (Prod.snd ⁻¹' definition75ClosedScheduleTimeDomain schedule layers tau tMin :
        Set (Definition73AllEdgeRealAssociatedVariables d M)) :=
    (measurableSet_definition75ClosedScheduleTimeDomain schedule layers tau tMin).preimage
      measurable_snd
  have hraw :
      (definition73ScheduledFixedStateKernel presentations hpath schedule
        epsilon zFixed state).map definition73ForgetFixedPhaseTimeState =
      definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon)
        (definition73ForgetFixedPhaseTimeState state) := by
    have h := congrArg
      (fun kernel : Kernel (Definition73FixedPhaseTimeState d M zFixed)
          (Definition73AllEdgeRealAssociatedVariables d M) ↦ kernel state)
      (RawIncidence.definition73ScheduledFixedStateKernel_map_forget_eq_raw_of_topEdgesIntegrated
        presentations hpath schedule hintegrated epsilon zFixed)
    simpa only [Kernel.map_apply _ measurable_definition73ForgetFixedPhaseTimeState,
      Kernel.comap_apply] using h
  have hboundary := schedule.definition73RawBottomBoundaryKernel_apply_eq_of_bottomEndAgreement
    hpath presentations epsilon (definition73BottomEndPhaseRestriction state.1.1)
    (definition73ForgetFixedPhaseTimeState state) (fun _ ↦ rfl)
  rw [definition75DynamicLowerScheduledFixedStateKernel_apply_eq_restrict_closedTimeDomain
      presentations hpath schedule layers tau tMin epsilon zFixed state]
  calc
    _ = ((definition73ScheduledFixedStateKernel presentations hpath schedule
        epsilon zFixed state).map definition73ForgetFixedPhaseTimeState).restrict
          (Prod.snd ⁻¹' definition75ClosedScheduleTimeDomain schedule layers tau tMin) :=
      (Measure.restrict_map measurable_definition73ForgetFixedPhaseTimeState htime).symm
    _ = _ := by rw [hraw, ← hboundary]

/-- Projecting the same actual dynamic fiber to nonbottom phases and all
atom times gives the conditional kernel restricted to the identical closed
time set. No phase or time coordinate is silently reindexed. -/
theorem definition75DynamicLowerScheduledFixedStateKernel_map_integration_eq_conditional_restrict_of_topEdgesIntegrated
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hintegrated : ∀ atom, (presentations atom).Definition73TopEdgesIntegrated)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    (definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed state).map
      (fun final ↦ definition75RestrictIntegrationPhaseTime
        (definition73ForgetFixedPhaseTimeState final)) =
      (schedule.definition75ConditionalIntegrationKernel presentations epsilon
        (definition73BottomEndPhaseRestriction state.1.1)).restrict
          (Prod.snd ⁻¹' definition75ClosedScheduleTimeDomain schedule layers tau tMin :
            Set (Definition75IntegrationPhaseTimeConfiguration d M)) := by
  calc
    _ = ((definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed state).map
          definition73ForgetFixedPhaseTimeState).map definition75RestrictIntegrationPhaseTime :=
      (Measure.map_map measurable_definition75RestrictIntegrationPhaseTime
        measurable_definition73ForgetFixedPhaseTimeState).symm
    _ = _ := by
      rw [schedule.definition75DynamicLowerScheduledFixedStateKernel_map_forget_eq_boundary_restrict_of_topEdgesIntegrated
        hpath presentations hintegrated layers tau tMin epsilon zFixed state]
      exact (schedule.definition75ConditionalIntegrationKernel_restrict_time
        presentations epsilon (definition73BottomEndPhaseRestriction state.1.1)
        (measurableSet_definition75ClosedScheduleTimeDomain schedule layers tau tMin)).symm

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
