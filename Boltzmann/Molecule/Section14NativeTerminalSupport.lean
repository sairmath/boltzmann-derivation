module

public import Boltzmann.Molecule.ActualTerminalAllEdgeOrigin
public import Boltzmann.Molecule.ComponentRestrictionTimeDomain
public import Boltzmann.Molecule.Section14RootSegmentOriginalInput
public import Boltzmann.Molecule.Section14RootSegmentData

/-!
# The actual Section 14 cases satisfy every terminal support condition

The original strict D implies the weaker regularized D, and each actual
cut/output restriction preserves its strict clock constraints. Existing
terminal phase readers retain one original native edge per terminal edge.
Together with the copied original contact support this supplies the
contact, clock, spatial and velocity hypotheses of the existing local
terminal estimates. No converse domain equality or source composition is
asserted, and the full original D remains part of the actual test.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalCoordinateChart ActualTerminalAllEdgeOrigin ActualTerminalLocalLaws
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.GeneralCutParent
open RetainedFixedTopDisintegration
noncomputable section

private theorem cut_time_domain (source : MoleculeData) (wf : source.WellFormed)
    (selection : Finset source.incidence.Atom) (tau : PositiveLayerWidth)
    (times : Definition73RealAtomTimes source.incidence)
    (domain : times ∈ definition73RealAssociatedTimeDomain source.layers tau) :
    times ∈ definition73RealAssociatedTimeDomain (generalCutData source wf selection).layers tau := by
  refine ⟨domain.1, ?_⟩
  intro parent child relation
  have chain := generalCutRaw_parent_original_transGen wf.linePathWellFormed wf.parentAcyclic
    selection parent child relation
  clear relation
  induction chain with
  | single step => exact domain.2 _ _ step
  | tail _ step ih => exact (domain.2 _ _ step).trans ih

private theorem output_time_domain (source : MoleculeData) (wf : source.WellFormed)
    (selection : Finset source.incidence.Atom) (tau : PositiveLayerWidth)
    (times : Definition73RealAtomTimes source.incidence)
    (domain : times ∈ definition73RealAssociatedTimeDomain source.layers tau) (side : Bool) :
    (fun atom => times (generalCutOutputAtomEquiv source wf selection side atom).val) ∈
      definition73RealAssociatedTimeDomain (generalCutOutputData source wf selection side).layers tau :=
  (generalCutOutputRealization source wf selection side).pullbackRealAtomTimes_mem_realAssociatedTimeDomain
    tau times (cut_time_domain source wf selection tau times domain)

/-- The original strict time domain supplies every complete actual
terminal clock tuple, with both children and all empty terminals kept.
This existing transport is also used by the supported Section14 input
allocation, before local native integration. -/
theorem terminal_time_domain {source : MoleculeData} {wf : source.WellFormed}
    (tree : CutTree source wf) (d : ℕ) (tau : PositiveLayerWidth) :
    ∀ input : Definition73RealAssociatedVariables d source.incidence,
      input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau →
      ∀ terminal : TerminalComponent tree,
        (terminalMeasurableEquiv tree d input terminal).2 ∈
          definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau := by
  induction tree with
  | leaf source wf =>
      intro input domain terminal
      exact (ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf {terminal}).pullbackRealAtomTimes_mem_realAssociatedTimeDomain tau input.2 domain
  | @cut source wf selection free fixed ihFree ihFixed =>
      intro input domain terminal
      cases terminal with
      | inl terminal =>
          apply ihFree (generalCutOutputRealAssociatedMeasurableEquiv source wf selection d input).1 ?_ terminal
          have same : (generalCutOutputRealAssociatedMeasurableEquiv source wf selection d input).1.2 =
              fun atom => input.2 (generalCutOutputAtomEquiv source wf selection true atom).val := by
            funext atom
            exact generalCutOutputRealAssociatedMeasurableEquiv_free_time source wf selection d input atom
          rw [same]
          exact output_time_domain source wf selection tau input.2 domain true
      | inr terminal =>
          apply ihFixed (generalCutOutputRealAssociatedMeasurableEquiv source wf selection d input).2 ?_ terminal
          have same : (generalCutOutputRealAssociatedMeasurableEquiv source wf selection d input).2.2 =
              fun atom => input.2 (generalCutOutputAtomEquiv source wf selection false atom).val := by
            funext atom
            exact generalCutOutputRealAssociatedMeasurableEquiv_fixed_time source wf selection d input atom
          rw [same]
          exact output_time_domain source wf selection tau input.2 domain false

private theorem glue_restrictions {M : RawIncidence} {d : ℕ}
    (phase : Definition73AllEdgePhaseConfiguration d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M phase)
      (definition73RestrictStarPhase d M phase) = phase :=
  congrArg Subtype.val
    ((definition73StarPhaseFixedFiberMeasurableEquiv d M
      (definition73RestrictFixedPhase d M phase)).apply_symm_apply ⟨phase, fun _ => rfl⟩)

/-- Every actual terminal read from a localized Choice 2 case satisfies
its native contact, strict D and all-edge spatial/velocity conditions.
The hypothesis uses exactly the copied original contact support already
proved for the actual case tests, and retains the original D via recovery. -/
theorem localized_case_terminal_support
    (source : MoleculeData) (wf : source.WellFormed) (root : FixedTopEdge source.incidence)
    (noLinks : source.incidence.linkCount = 0)
    (singleLayer : source.layers.bounds.ellLo = source.layers.bounds.ellHi)
    (tree : CutTree (data source wf root noLinks) (data_wellFormed source wf root noLinks singleLayer))
    {d : ℕ} (original : source.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (centers : (incidence root).Edge → Position d) (radius speed : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (incidence root))
    (contact : state ∈ stateCopy root ''
      {before : Definition73AllEdgeRealAssociatedVariables d source.incidence |
        ∀ atom, before ∈ (original atom).definition73RegularContactStateSet epsilon})
    (domain : (stateRecover root state).2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (support : ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed) :
    ∀ terminal : TerminalComponent tree,
      let value := terminalState tree d (definition73RestrictFixedPhase d (incidence root) state.1)
        (definition73RestrictStarPhase d (incidence root) state.1, state.2) terminal
      (∀ atom, value ∈ (terminalPresentations tree (presentations root original) terminal atom).definition73RegularContactStateSet epsilon) ∧
      value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau ∧
      ∀ edge : (terminalData tree terminal).incidence.Edge,
        ‖(value.1 edge).1 - centers (terminalOriginalEdge tree terminal edge)‖ ≤ radius ∧
          ‖(value.1 edge).2‖ ≤ speed := by
  have regular : ∀ atom : (incidence root).Atom,
      state ∈ (presentations root original atom).definition73RegularContactStateSet epsilon := by
    obtain ⟨before, regular, rfl⟩ := contact
    exact stateCopy_regularContact root original epsilon before regular
  have nativeDomain : state.2 ∈ definition73RealAssociatedTimeDomain (data source wf root noLinks).layers tau := by
    refine ⟨domain.1, ?_⟩
    intro parent child relation
    exact domain.2 parent child (raw_parent_original root parent child relation)
  intro terminal value
  refine ⟨terminal_regularContact_of_allEdge tree d (presentations root original) epsilon state regular terminal,
    terminal_time_domain tree d tau _ nativeDomain terminal, ?_⟩
  intro edge
  have readback := terminalState_phase_eq_original tree terminal edge d
    (definition73RestrictFixedPhase d (incidence root) state.1)
    (definition73RestrictStarPhase d (incidence root) state.1, state.2)
  change value.1 edge = definition73GlueFixedPhase d (incidence root)
    (definition73RestrictFixedPhase d (incidence root) state.1)
    (definition73RestrictStarPhase d (incidence root) state.1) (terminalOriginalEdge tree terminal edge) at readback
  rw [glue_restrictions] at readback
  rw [readback]
  exact support _

end
end Boltzmann.Molecule.Section14RootSegment
