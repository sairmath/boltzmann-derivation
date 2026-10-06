module

public import Boltzmann.Molecule.Section14RootSegmentStar
public import Boltzmann.Molecule.Section14RootSegmentAnchors

/-!
# The actual root-segment state in native fixed-parameter coordinates

The proved E-star volume chart and the proved original-fiber root anchors
are composed here. On every actual original fixed-root fiber, the copied
state is exactly the native target gluing of the transformed integration
variables and the constant original root phase. All signed clocks remain
literal. This fixes the parameters and variables used in the pending native
operator comparison; it does not define a new measure by pushforward.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

theorem variablesEquiv_phase_apply {d : ℕ} (input : Definition73RealAssociatedVariables d M)
    (edge : Definition73StarEdge (incidence root)) :
    (variablesEquiv root d input).1 edge = input.1 (starOriginal root edge) := by
  have evaluation := MeasurableEquiv.piCongrLeft_apply_apply (starEquiv root)
    (β := fun _ => PhasePoint d) input.1 ((starEquiv root).symm edge)
  change (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73StarEdge (incidence root) => PhasePoint d)
    (starEquiv root) input.1) edge = input.1 ((starEquiv root).symm edge)
  simpa only [Equiv.apply_symm_apply] using evaluation

/-- The integration chart reads precisely the star coordinates of the copied state. -/
theorem variablesEquiv_restrict_stateCopy {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    variablesEquiv root d (definition73RestrictStarPhase d M state.1, state.2) =
      (definition73RestrictStarPhase d (incidence root) (stateCopy root state).1, state.2) := by
  apply Prod.ext
  · funext edge
    rw [variablesEquiv_phase_apply]
    rfl
  · rfl

/-- Agreement with the derived constant fixed block identifies the SAME
copied state with the existing native star/fixed gluing, including clocks. -/
theorem stateCopy_eq_native_glue {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M) (fixed : PhasePoint d)
    (anchors : ∀ edge : Definition73FixedEdge (incidence root),
      (stateCopy root state).1 edge.val = fixed) :
    stateCopy root state =
      (definition73GlueFixedPhase d (incidence root) (fun _ => fixed)
        (variablesEquiv root d (definition73RestrictStarPhase d M state.1, state.2)).1,
        (variablesEquiv root d (definition73RestrictStarPhase d M state.1, state.2)).2) := by
  rw [variablesEquiv_restrict_stateCopy]
  apply Prod.ext
  · let fiber : Definition73FixedPhaseFiber d (incidence root) (fun _ => fixed) :=
      ⟨(stateCopy root state).1, anchors⟩
    exact (congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d (incidence root)
        (fun _ => fixed)).apply_symm_apply fiber)).symm
  · rfl

/-- The every-root native parameter statement needed by the actual operator
comparison. The only source is the existing original retained kernel. -/
theorem ae_retained_native_glue {d : ℕ} (originalSchedule : M.Definition73AtomLinearization)
    (path : M.LinePathWellFormed)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (original : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (fixed : FixedTopPhase d M) :
    ∀ᵐ state ∂retainedFixedTopKernel originalSchedule path original epsilon fixed,
      stateCopy root state =
        (definition73GlueFixedPhase d (incidence root) (fun _ => fixed root)
          (variablesEquiv root d (definition73RestrictStarPhase d M state.1, state.2)).1,
          (variablesEquiv root d (definition73RestrictStarPhase d M state.1, state.2)).2) := by
  filter_upwards [ae_retained_fixedCopies root originalSchedule path uniqueFixed original positive fixed]
    with state supported
  exact stateCopy_eq_native_glue root state (fixed root) supported.1

end
end Boltzmann.Molecule.Section14RootSegment
