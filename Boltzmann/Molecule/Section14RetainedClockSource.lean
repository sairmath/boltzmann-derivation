module

public import Boltzmann.Molecule.Section14RawClockSource
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration

/-!
# The every-fixed-root clock change used in (14.2)

The actual backward source clock identity and free-transport invariance of
the existing complementary top volume prove the clock identity of the
existing retained kernel, at every fixed top tuple. The original fixed and
complementary line identities, including empty lines, remain present. This
is the measure change required to use the first-layer normalization in
Section 14; no new conditional measure is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory RetainedFixedTopDisintegration RegularJointBackwardAssembly

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem topSplit_shift (path : M.LinePathWellFormed) (origin : ℝ)
    (top : Definition73LinePhaseConfiguration d M) :
    topSplit path (fun line => Kinetic.freeTransport (-origin) (top line)) =
      (fun edge => Kinetic.freeTransport (-origin) ((topSplit path top).1 edge),
        fun line => Kinetic.freeTransport (-origin) ((topSplit path top).2 line)) := by
  simp only [topSplit_apply]

private theorem topSplit_symm_shift (path : M.LinePathWellFormed) (origin : ℝ)
    (fixed : FixedTopPhase d M) (other : ComplementTopPhase d path) :
    (fun line => Kinetic.freeTransport (-origin) ((topSplit path).symm (fixed, other) line)) =
      (topSplit path).symm (fun edge => Kinetic.freeTransport (-origin) (fixed edge),
        fun line => Kinetic.freeTransport (-origin) (other line)) := by
  apply (topSplit path).injective
  rw [topSplit_shift, (topSplit path).apply_symm_apply, (topSplit path).apply_symm_apply]

/-- The actual retained source satisfies the coefficient-one clock change
at every fixed top input. The complementary native volume is changed by
the genuine free-transport shear, not by restriction of a joint AE law. -/
theorem section14_retainedFixedTopKernel_clockOrigin
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon origin : ℝ) (fixed : FixedTopPhase d M) :
    (retainedFixedTopKernel schedule path presentations epsilon fixed).map
        (definition73AllEdgeClockOriginMeasurableEquiv origin) =
      retainedFixedTopKernel schedule path presentations epsilon
        (fun edge => Kinetic.freeTransport (-origin) (fixed edge)) := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have shiftedMeas : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      Q (definition73AllEdgeClockOriginMeasurableEquiv origin state)) :=
    hQ.comp (definition73AllEdgeClockOriginMeasurableEquiv origin).measurable
  rw [lintegral_map hQ (definition73AllEdgeClockOriginMeasurableEquiv origin).measurable,
    lintegral_retainedFixedTopKernel schedule path presentations epsilon fixed shiftedMeas,
    lintegral_retainedFixedTopKernel schedule path presentations epsilon
      (fun edge => Kinetic.freeTransport (-origin) (fixed edge)) hQ]
  calc
    _ = ∫⁻ other : ComplementTopPhase d path,
        ∫⁻ state, Q state ∂backwardRegularStateKernel schedule path presentations epsilon
          ((topSplit path).symm (fun edge => Kinetic.freeTransport (-origin) (fixed edge),
            fun line => Kinetic.freeTransport (-origin) (other line))) := by
      apply lintegral_congr
      intro other
      rw [← lintegral_map hQ (definition73AllEdgeClockOriginMeasurableEquiv origin).measurable,
        section14_backwardRegularStateKernel_clockOrigin, topSplit_symm_shift]
    _ = _ := by
      have preserving : MeasurePreserving
          (fun other : ComplementTopPhase d path =>
            fun line => Kinetic.freeTransport (-origin) (other line)) volume volume :=
        MeasureTheory.volume_preserving_pi (fun _ : ComplementTopLine path =>
          Kinetic.measurePreserving_freeTransport (-origin))
      exact preserving.lintegral_comp
        (hQ.lintegral_kernel.comp ((topSplit path).symm.measurable.comp
          (measurable_const.prodMk measurable_id)))

end
end Boltzmann.Molecule
