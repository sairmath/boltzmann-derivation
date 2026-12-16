module

public import Boltzmann.Molecule.Section14RootSegmentTopInput
public import Boltzmann.Molecule.Section14RootSegmentPhases

/-!
# The native regularized source on the original complementary top volume

Rewrite the independently constructed target retained kernel by its actual
definition, then apply the proved complementary volume chart and exact
top-input identity. The target operator is thereby expressed using the
original complementary top variables and the precise projected original
top tuple. This is an unconditional native-source identity at every root.
The remaining comparison is between the actual backward recursions; no
such equality is assumed or concluded in this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory ProbabilityTheory RetainedFixedTopDisintegration
open RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

/-- The actual target retained operator integrates over precisely the old
complementary top volume. All new fixed tops take the supplied old root. -/
theorem lintegral_native_target_original_top {d : ℕ}
    (originalSchedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (original : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : FixedTopPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d (incidence root) → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel (schedule root originalSchedule)
      (incidence_linePathWellFormed root path acyclic) (presentations root original)
      epsilon (fun _ => fixed root)) =
      ∫⁻ other : ComplementTopPhase d path, ∫⁻ state, Q state
        ∂backwardRegularStateKernel (schedule root originalSchedule)
          (incidence_linePathWellFormed root path acyclic) (presentations root original)
          epsilon (topInput root ((topSplit path).symm (fixed, other))) := by
  let outputPath := incidence_linePathWellFormed root path acyclic
  let integrand := fun other : ComplementTopPhase d outputPath =>
    ∫⁻ state, Q state ∂backwardRegularStateKernel (schedule root originalSchedule)
      outputPath (presentations root original) epsilon
      ((topSplit outputPath).symm (fun _ => fixed root, other))
  have measurableIntegrand : Measurable integrand :=
    measurableQ.lintegral_kernel.comp ((topSplit outputPath).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  rw [lintegral_retainedFixedTopKernel (schedule root originalSchedule) outputPath
    (presentations root original) epsilon (fun _ => fixed root) measurableQ]
  calc
    _ = ∫⁻ other : ComplementTopPhase d path,
        integrand (complementPhaseEquiv root path acyclic d other) :=
      ((measurePreserving_complementPhaseEquiv root path acyclic d).lintegral_comp
        measurableIntegrand).symm
    _ = _ := by
      apply lintegral_congr
      intro other
      dsimp only [integrand, outputPath]
      rw [← topInput_split root path acyclic uniqueFixed fixed other]

end
end Boltzmann.Molecule.Section14RootSegment
