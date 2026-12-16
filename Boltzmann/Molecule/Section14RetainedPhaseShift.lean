module

public import Boltzmann.Molecule.Section14RawPhaseShift
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration

/-!
# Common phase translation of the actual retained source at every root

The original backward-source identity and translation invariance of the
existing complementary top volume prove the map identity of the actual
retained kernel, at every fixed top tuple. Fixed and complementary line
identities, including empty lines, remain. This is the retained-source
covariance required for the fixed-root localization before (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory RetainedFixedTopDisintegration RegularJointBackwardAssembly

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem topSplit_shift (path : M.LinePathWellFormed) (offset : PhasePoint d)
    (top : Definition73LinePhaseConfiguration d M) :
    topSplit path (fun line => (· + offset) (top line)) =
      (fun edge => (· + offset) ((topSplit path top).1 edge),
        fun line => (· + offset) ((topSplit path top).2 line)) := by
  simp only [topSplit_apply]

private theorem topSplit_symm_shift (path : M.LinePathWellFormed) (offset : PhasePoint d)
    (fixed : FixedTopPhase d M) (other : ComplementTopPhase d path) :
    (fun line => (· + offset) ((topSplit path).symm (fixed, other) line)) =
      (topSplit path).symm (fun edge => (· + offset) (fixed edge),
        fun line => (· + offset) (other line)) := by
  apply (topSplit path).injective
  rw [topSplit_shift, (topSplit path).apply_symm_apply, (topSplit path).apply_symm_apply]

/-- The actual retained source satisfies the coefficient-one phase translation
at every fixed top input. The complementary native volume is changed by
the native phase translation, not by restriction of a joint AE law. -/
theorem section14_retainedFixedTopKernel_phaseShift
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (offset : PhasePoint d) (fixed : FixedTopPhase d M) :
    (retainedFixedTopKernel schedule path presentations epsilon fixed).map
        ((Section14RootPhaseShift.stateShiftHomeomorph offset).toMeasurableEquiv) =
      retainedFixedTopKernel schedule path presentations epsilon
        (fun edge => (· + offset) (fixed edge)) := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have shiftedMeas : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      Q ((Section14RootPhaseShift.stateShiftHomeomorph offset).toMeasurableEquiv state)) :=
    hQ.comp ((Section14RootPhaseShift.stateShiftHomeomorph offset).toMeasurableEquiv).measurable
  rw [lintegral_map hQ ((Section14RootPhaseShift.stateShiftHomeomorph offset).toMeasurableEquiv).measurable,
    lintegral_retainedFixedTopKernel schedule path presentations epsilon fixed shiftedMeas,
    lintegral_retainedFixedTopKernel schedule path presentations epsilon
      (fun edge => (· + offset) (fixed edge)) hQ]
  calc
    _ = ∫⁻ other : ComplementTopPhase d path,
        ∫⁻ state, Q state ∂backwardRegularStateKernel schedule path presentations epsilon
          ((topSplit path).symm (fun edge => (· + offset) (fixed edge),
            fun line => (· + offset) (other line))) := by
      apply lintegral_congr
      intro other
      rw [← lintegral_map hQ ((Section14RootPhaseShift.stateShiftHomeomorph offset).toMeasurableEquiv).measurable,
        section14_backwardRegularStateKernel_phaseShift, topSplit_symm_shift]
    _ = _ := by
      have preserving : MeasurePreserving
          (fun other : ComplementTopPhase d path =>
            fun line => (· + offset) (other line)) volume volume :=
        MeasureTheory.volume_preserving_pi (fun _ : ComplementTopLine path =>
          (measurePreserving_add_right (volume : Measure (Position d)) offset.1).prod
            (measurePreserving_add_right (volume : Measure (Velocity d)) offset.2))
      exact preserving.lintegral_comp
        (hQ.lintegral_kernel.comp ((topSplit path).symm.measurable.comp
          (measurable_const.prodMk measurable_id)))

end
end Boltzmann.Molecule
