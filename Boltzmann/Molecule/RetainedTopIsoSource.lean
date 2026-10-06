module

public import Boltzmann.Molecule.FixedTopIsoVolume
public import Boltzmann.Molecule.BackwardIsoSource
public import Boltzmann.Molecule.Definition73IncidenceIsoRegularState

/-!
# Every-input retained-top transport: integration step

The private integration
step consumes POINTWISE backward-kernel covariance; the public theorem proves
that input by C2366's genuine backward recursions. C2364 supplies the actual
empty-cut incidence isomorphism and its literal finite alignment. Every fixed
tuple and the complete arbitrary measurable test remain; no joint-volume AE
assertion is restricted to a fixed slice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedTopIsoSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RegularJointBackwardAssembly FixedTopIsoVolume
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M N : RawIncidence} {d : ℕ}

private theorem map_retained_of_backward
    (iso : RawIncidenceIso M N)
    (sourceSchedule : M.Definition73AtomLinearization)
    (sourcePath : M.LinePathWellFormed)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (targetSchedule : N.Definition73AtomLinearization)
    (targetPath : N.LinePathWellFormed)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (backward : ∀ top : Definition73LinePhaseConfiguration d M,
      (backwardRegularStateKernel sourceSchedule sourcePath sourcePresentations epsilon top).map
          (iso.definition73RealStateMeasurableEquiv d) =
        backwardRegularStateKernel targetSchedule targetPath targetPresentations epsilon
          (MeasurableEquiv.piCongrLeft (fun _ : N.Line => PhasePoint d) iso.lineEquiv top))
    (fixed : FixedTopPhase d M) :
    (retainedFixedTopKernel sourceSchedule sourcePath sourcePresentations epsilon fixed).map
        (iso.definition73RealStateMeasurableEquiv d) =
      retainedFixedTopKernel targetSchedule targetPath targetPresentations epsilon
        (fixedPhaseEquiv iso d fixed) := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have hQE : Measurable (fun z => Q (iso.definition73RealStateMeasurableEquiv d z)) :=
    hQ.comp (iso.definition73RealStateMeasurableEquiv d).measurable
  rw [lintegral_map hQ (iso.definition73RealStateMeasurableEquiv d).measurable,
    lintegral_retainedFixedTopKernel sourceSchedule sourcePath sourcePresentations epsilon
      fixed hQE,
    lintegral_retainedFixedTopKernel targetSchedule targetPath targetPresentations epsilon
      (fixedPhaseEquiv iso d fixed) hQ]
  calc
    _ = ∫⁻ other : ComplementTopPhase d sourcePath,
        ∫⁻ state, Q state
          ∂backwardRegularStateKernel targetSchedule targetPath targetPresentations epsilon
            ((topSplit targetPath).symm (fixedPhaseEquiv iso d fixed,
              complementPhaseEquiv iso sourcePath targetPath d other)) := by
      apply lintegral_congr
      intro other
      rw [← lintegral_map hQ (iso.definition73RealStateMeasurableEquiv d).measurable,
        backward, topSplit_symm_transport]
    _ = _ :=
      (measurePreserving_complementPhaseEquiv iso sourcePath targetPath d).lintegral_comp
        (hQ.lintegral_kernel.comp ((topSplit targetPath).symm.measurable.comp
          (measurable_const.prodMk measurable_id)))

/-- Genuine retained-source transport at EVERY boundary. Its only alignments
are the literal schedule ranks and four ordered ports; the backward source
identity and coefficient-one complementary-volume change are both proved. -/
theorem map_retainedFixedTopKernel_iso
    (iso : RawIncidenceIso M N)
    (sourceSchedule : M.Definition73AtomLinearization)
    (sourcePath : M.LinePathWellFormed)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (targetSchedule : N.Definition73AtomLinearization)
    (targetPath : N.LinePathWellFormed)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (rankAlign : ∀ atom : M.Atom,
      (targetSchedule.indexOf (iso.atomEquiv atom)).val =
        (sourceSchedule.indexOf atom).val)
    (presentationAlign : ∀ atom : M.Atom,
      targetPresentations (iso.atomEquiv atom) =
        iso.definition73TransportAtomBranchPresentation (sourcePresentations atom))
    (epsilon : ℝ) (fixed : FixedTopPhase d M) :
    (retainedFixedTopKernel sourceSchedule sourcePath sourcePresentations epsilon fixed).map
        (iso.definition73RealStateMeasurableEquiv d) =
      retainedFixedTopKernel targetSchedule targetPath targetPresentations epsilon
        (fixedPhaseEquiv iso d fixed) :=
  map_retained_of_backward iso sourceSchedule sourcePath sourcePresentations
    targetSchedule targetPath targetPresentations epsilon
    (BackwardIsoSource.backwardRegularStateKernel_map_iso iso
      sourceSchedule sourcePath sourcePresentations targetSchedule targetPath targetPresentations
      rankAlign presentationAlign epsilon) fixed

/-- The same every-input law retains an arbitrary complete measurable test.
There is no factorization, source-matching, support or mass premise. -/
theorem lintegral_retainedFixedTopKernel_iso
    (iso : RawIncidenceIso M N)
    (sourceSchedule : M.Definition73AtomLinearization)
    (sourcePath : M.LinePathWellFormed)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (targetSchedule : N.Definition73AtomLinearization)
    (targetPath : N.LinePathWellFormed)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (rankAlign : ∀ atom : M.Atom,
      (targetSchedule.indexOf (iso.atomEquiv atom)).val =
        (sourceSchedule.indexOf atom).val)
    (presentationAlign : ∀ atom : M.Atom,
      targetPresentations (iso.atomEquiv atom) =
        iso.definition73TransportAtomBranchPresentation (sourcePresentations atom))
    (epsilon : ℝ) (fixed : FixedTopPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d N → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ state, Q (iso.definition73RealStateMeasurableEquiv d state)
        ∂retainedFixedTopKernel sourceSchedule sourcePath sourcePresentations epsilon fixed =
      ∫⁻ state, Q state
        ∂retainedFixedTopKernel targetSchedule targetPath targetPresentations epsilon
          (fixedPhaseEquiv iso d fixed) := by
  rw [← lintegral_map hQ (iso.definition73RealStateMeasurableEquiv d).measurable,
    map_retainedFixedTopKernel_iso iso sourceSchedule sourcePath sourcePresentations
      targetSchedule targetPath targetPresentations rankAlign presentationAlign epsilon fixed]

end

end Boltzmann.Molecule.RetainedTopIsoSource
