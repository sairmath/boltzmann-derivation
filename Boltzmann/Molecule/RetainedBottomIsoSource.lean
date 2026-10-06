module

public import Boltzmann.Molecule.FixedTopIsoVolume
public import Boltzmann.Molecule.Definition73IncidenceIsoRegularJoint
public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration

/-!
# Every-boundary retained-bottom source transport

The existing incidence isomorphism reindexes the ACTUAL fixed and
complementary bottom subcarriers. Integrating the proved every-bottom raw
kernel covariance over exactly the complementary phases gives the source
identity for every supplied fixed-bottom tuple. Empty ends remain in that
complement; no bottom volume or fiber mass is normalized away.

The schedules and genuine presentation families on both sides are arbitrary.
The raw bottom source theorem already proves independence of their choices,
so no rank or ordered-presentation alignment is added. No joint-volume AE
identity is restricted to a fixed slice. The complete raw state, every edge
phase, all signed clocks and an arbitrary measurable whole-state test remain.

This is the transport step needed by the actual emptyFixedIso.symm consumer,
not an EMPTY-cut current-boundary identification, TOTAL-cut composition or
bottom fixed-tree recursion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedBottomIsoSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M N : RawIncidence} {d : ℕ}

attribute [local instance 2000] Fintype.ofFinite

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

/-- The existing bottom-end isomorphism restricted to ORIGINAL fixed ends. -/
def fixedEdgeEquiv (iso : RawIncidenceIso M N) :
    FixedBottomEdge M ≃ FixedBottomEdge N :=
  iso.bottomEndEquiv.subtypeEquiv
    (fun edge => (FixedTopIsoVolume.fixed_mem_map iso edge.1).symm)

/-- Its complementary restriction retains all original empty bottom ends. -/
def complementEdgeEquiv (iso : RawIncidenceIso M N) :
    ComplementBottomEdge M ≃ ComplementBottomEdge N :=
  iso.bottomEndEquiv.subtypeEquiv
    (fun edge => not_congr (FixedTopIsoVolume.fixed_mem_map iso edge.1).symm)

/-- Actual supplied fixed-bottom phase-coordinate reindexing. -/
def fixedPhaseEquiv (iso : RawIncidenceIso M N) (d : ℕ) :
    FixedBottomPhase d M ≃ᵐ FixedBottomPhase d N :=
  MeasurableEquiv.piCongrLeft (fun _ : FixedBottomEdge N => PhasePoint d)
    (fixedEdgeEquiv iso)

/-- Reindex only the bottom phases integrated in the retained kernel. -/
def complementPhaseEquiv (iso : RawIncidenceIso M N) (d : ℕ) :
    ComplementBottomPhase d M ≃ᵐ ComplementBottomPhase d N :=
  MeasurableEquiv.piCongrLeft (fun _ : ComplementBottomEdge N => PhasePoint d)
    (complementEdgeEquiv iso)

/-- The literal complementary coordinate reindexing has coefficient one. -/
theorem measurePreserving_complementPhaseEquiv (iso : RawIncidenceIso M N) (d : ℕ) :
    MeasurePreserving (complementPhaseEquiv iso d)
      (volume : Measure (ComplementBottomPhase d M))
      (volume : Measure (ComplementBottomPhase d N)) :=
  volume_measurePreserving_piCongrLeft (fun _ : ComplementBottomEdge N => PhasePoint d)
    (complementEdgeEquiv iso)

/-- The exact fixed/complement split commutes with the SAME bottom chart. -/
theorem bottomSplit_transport (iso : RawIncidenceIso M N) (d : ℕ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    bottomSplit d N (iso.definition73BottomPhaseMeasurableEquiv d bottom) =
      (fixedPhaseEquiv iso d (bottomSplit d M bottom).1,
        complementPhaseEquiv iso d (bottomSplit d M bottom).2) := by
  apply Prod.ext
  · funext edge
    obtain ⟨old, rfl⟩ := (fixedEdgeEquiv iso).surjective edge
    change (MeasurableEquiv.piCongrLeft (fun _ : N.BottomEnd => PhasePoint d)
      iso.bottomEndEquiv bottom) (iso.bottomEndEquiv old.1) =
      (MeasurableEquiv.piCongrLeft (fun _ : FixedBottomEdge N => PhasePoint d)
        (fixedEdgeEquiv iso) (fun edge => bottom edge.1)) (fixedEdgeEquiv iso old)
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  · funext edge
    obtain ⟨old, rfl⟩ := (complementEdgeEquiv iso).surjective edge
    change (MeasurableEquiv.piCongrLeft (fun _ : N.BottomEnd => PhasePoint d)
      iso.bottomEndEquiv bottom) (iso.bottomEndEquiv old.1) =
      (MeasurableEquiv.piCongrLeft (fun _ : ComplementBottomEdge N => PhasePoint d)
        (complementEdgeEquiv iso) (fun edge => bottom edge.1)) (complementEdgeEquiv iso old)
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]

/-- Reconstructing the full bottom tuple commutes with literal reindexing. -/
theorem bottomSplit_symm_transport (iso : RawIncidenceIso M N) (d : ℕ)
    (fixed : FixedBottomPhase d M) (other : ComplementBottomPhase d M) :
    iso.definition73BottomPhaseMeasurableEquiv d ((bottomSplit d M).symm (fixed, other)) =
      (bottomSplit d N).symm (fixedPhaseEquiv iso d fixed, complementPhaseEquiv iso d other) := by
  apply (bottomSplit d N).injective
  rw [bottomSplit_transport, (bottomSplit d M).apply_symm_apply,
    (bottomSplit d N).apply_symm_apply]

/-- Genuine retained-bottom source transport at EVERY supplied fixed tuple.
The raw source covariance and coefficient-one complementary-volume change
are proved internally. No rank, presentation-alignment, source-identity,
almost-everywhere parameter, positivity or mass premise occurs. -/
theorem map_retainedFixedBottomKernel_iso
    (iso : RawIncidenceIso M N)
    (sourcePath : M.LinePathWellFormed)
    (sourceSchedule : M.Definition73AtomLinearization)
    (targetSchedule : N.Definition73AtomLinearization)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedBottomPhase d M) :
    (retainedFixedBottomKernel sourceSchedule sourcePresentations epsilon fixed).map
        (iso.definition73RealStateMeasurableEquiv d) =
      retainedFixedBottomKernel targetSchedule targetPresentations epsilon
        (fixedPhaseEquiv iso d fixed) := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have hQE : Measurable (fun state => Q (iso.definition73RealStateMeasurableEquiv d state)) :=
    hQ.comp (iso.definition73RealStateMeasurableEquiv d).measurable
  rw [lintegral_map hQ (iso.definition73RealStateMeasurableEquiv d).measurable,
    lintegral_retainedFixedBottomKernel sourceSchedule sourcePresentations epsilon fixed hQE,
    lintegral_retainedFixedBottomKernel targetSchedule targetPresentations epsilon
      (fixedPhaseEquiv iso d fixed) hQ]
  calc
    _ = ∫⁻ other : ComplementBottomPhase d M, ∫⁻ state, Q state
        ∂targetSchedule.definition73RawBottomBoundaryKernel targetPresentations epsilon
          ((bottomSplit d N).symm
            (fixedPhaseEquiv iso d fixed, complementPhaseEquiv iso d other)) := by
      apply lintegral_congr
      intro other
      rw [← lintegral_map hQ (iso.definition73RealStateMeasurableEquiv d).measurable,
        iso.definition73RawBottomBoundaryKernel_map_realStateMeasurableEquiv_eq
          sourcePath sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon,
        bottomSplit_symm_transport]
    _ = _ := (measurePreserving_complementPhaseEquiv iso d).lintegral_comp
      (hQ.lintegral_kernel.comp ((bottomSplit d N).symm.measurable.comp
        (measurable_const.prodMk measurable_id)))

/-- The SAME arbitrary complete test under the every-fixed-tuple source law.
Infinite integrals are permitted; nothing is divided out or normalized. -/
theorem lintegral_retainedFixedBottomKernel_iso
    (iso : RawIncidenceIso M N)
    (sourcePath : M.LinePathWellFormed)
    (sourceSchedule : M.Definition73AtomLinearization)
    (targetSchedule : N.Definition73AtomLinearization)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : FixedBottomPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d N → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ state, Q (iso.definition73RealStateMeasurableEquiv d state)
        ∂retainedFixedBottomKernel sourceSchedule sourcePresentations epsilon fixed =
      ∫⁻ state, Q state ∂retainedFixedBottomKernel targetSchedule targetPresentations epsilon
        (fixedPhaseEquiv iso d fixed) := by
  rw [← lintegral_map hQ (iso.definition73RealStateMeasurableEquiv d).measurable,
    map_retainedFixedBottomKernel_iso iso sourcePath sourceSchedule targetSchedule
      sourcePresentations targetPresentations epsilon fixed]

end

end Boltzmann.Molecule.RetainedBottomIsoSource
