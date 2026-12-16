module

public import Boltzmann.Molecule.Section14SingleRootFiniteCompacts
public import Boltzmann.Molecule.Section14RootSegmentOriginalInput

/-!
# Finite compact mass at the actual copied Section 14 root boundary

Transport the proved original compact finiteness through the EXISTING
Point 4 native measure identity. Recovery is continuous and a literal left
inverse of copying, so each compact target is controlled by its compact
recovered image. Multiple copied fixed tops remain at the same supplied
original phase. No singleton hypothesis is imposed on the regularized carrier.
Consumer: integrability of actual localized qCase tests in (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration Section14SingleRootFiniteCompacts
open scoped ENNReal
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

private theorem continuous_recover (d : ℕ) : Continuous (stateRecover root (d := d)) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro edge
    by_cases split : SplitAt root edge
    · change Continuous (fun state : Definition73AllEdgeRealAssociatedVariables d (incidence root) =>
        if h : SplitAt root edge then state.1 (edgeNaming root (.inr (⟨edge, h⟩, .bottom)))
          else state.1 (edgeNaming root (.inl ⟨edge, h⟩)))
      simp only [dite_eq_left split]
      fun_prop
    · change Continuous (fun state : Definition73AllEdgeRealAssociatedVariables d (incidence root) =>
        if h : SplitAt root edge then state.1 (edgeNaming root (.inr (⟨edge, h⟩, .bottom)))
          else state.1 (edgeNaming root (.inl ⟨edge, h⟩)))
      simp only [dite_eq_right split]
      fun_prop
  · exact continuous_snd

/-- Compact finiteness for the actual regularized retained kernel at the
copied original root, derived from its proved original-source map identity. -/
theorem isFiniteMeasureOnCompacts_regularized {d : ℕ}
    (originalSchedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.val.val)
    (original : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (target : PhasePoint d) :
    IsFiniteMeasureOnCompacts
      (retainedFixedTopKernel (schedule root originalSchedule)
        (incidence_linePathWellFormed root path acyclic) (presentations root original)
        epsilon (fun _ => target)) := by
  have onlyRoot (edge : FixedTopEdge M) : edge = root := by
    apply Subtype.ext
    apply Subtype.ext
    exact uniqueFixed edge.val.val ((M.mem_fixedEndEdges edge.val.val).mp edge.property)
  letI := isFiniteMeasureOnCompacts_singleRoot originalSchedule path original hd positive
    root onlyRoot target
  rw [retainedFixedTopKernel_nativeComparison root originalSchedule path acyclic uniqueFixed
    original positive (fun _ => target)]
  constructor
  intro K compactK
  rw [Measure.map_apply (measurable_stateCopy root d) compactK.measurableSet]
  have included : stateCopy root ⁻¹' K ⊆ stateRecover root '' K := by
    intro state member
    exact ⟨stateCopy root state, member, stateRecover_stateCopy root state⟩
  exact lt_of_le_of_lt (measure_mono included)
    (compactK.image (continuous_recover root d)).measure_lt_top

end
end Boltzmann.Molecule.Section14RootSegment
