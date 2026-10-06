module

public import Boltzmann.Molecule.Definition73ClockedTopConfigurationDomination
public import Boltzmann.Molecule.Definition73ActualReductionCoordinateUniqueness

/-!
# Every actual reduction avoids clocked top-configuration null sets

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.3 and 3.6,
Definition 7.3, Remark 7.4(1), Proposition 7.5 and Remark 7.6,
printed pages 26--27 and 64--67. Every original line has its own actual
top end, including the original empty ends. At a FIXED real reading time,
the actual regular joint law's normalized, clocked top configuration has
already proved domination by ordinary physical configuration volume.

A measurable null set therefore has zero joint preimage mass. The actual
joint measure is the raw bottom kernel integrated against ALL original
bottom volume; the two finite enumerations of that SAME volume are
explicitly identified. The nonnegative integral-zero theorem gives zero
fiber mass only almost everywhere, never at every bottom. There are only
finitely many normalized labelings, so one exceptional set works for all
of them before any actual reduction is considered.

The genuine actual-reduction Dirac theorem then forces every such
reduction's clocked original top configuration to avoid the null set.
All actual particle counts and local horizons may vary AFTER bottom AE.
The displayed configuration is indexed by the original normalized lines;
no identification with physical particles of a differently sized reduction
is asserted. No measurable choice of reduction or aggregate-to-pointwise
mass normalization is used. This is not a physical endpoint reader,
prescribed-dynamics identity, input-sign bridge or Proposition 7.5 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical Set MeasureTheory ProbabilityTheory Boltzmann.HardSphere
open scoped NNReal ProbabilityTheory

noncomputable section

/-- One ordinary ALL-bottom exceptional set gives zero actual raw fiber
mass to the clocked top preimage for EVERY normalized labeling. -/
theorem ae_definition73RawBottomBoundaryKernel_clockedTop_preimage_null
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (time : ℝ)
    (nullSet : Set (Configuration d M.lineCount))
    (hmeas : MeasurableSet nullSet)
    (hnull : (volume : Measure (Configuration d M.lineCount)) nullSet = 0) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d M ∂volume,
      ∀ labels : NormalizedLineLabeling M,
        schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom
          ((fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
            fun particle ↦ Kinetic.freeTransport time
              (state.1 (hpath.lineEnds.topEndOf (labels.symm particle)).1)) ⁻¹'
                nullSet) = 0 := by
  apply ae_all_iff.mpr
  intro labels
  let kernel := schedule.definition73RawBottomBoundaryKernel (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
    fun particle ↦ Kinetic.freeTransport time
      (state.1 (hpath.lineEnds.topEndOf (labels.symm particle)).1)
  have readerMeasurable : Measurable reader := by
    apply measurable_pi_lambda
    intro particle
    exact (Kinetic.measurePreserving_freeTransport (d := d) time).measurable.comp
      ((measurable_pi_apply (hpath.lineEnds.topEndOf (labels.symm particle)).1).comp
        measurable_fst)
  have eventMeasurable : MeasurableSet (reader ⁻¹' nullSet) :=
    hmeas.preimage readerMeasurable
  have dominated :=
    schedule.definition73ScheduledRegularJointMeasure_restrict_map_clockedTop_le_volume
      hpath presentations hd he labels time Set.univ
  rw [Measure.restrict_univ] at dominated
  have mappedNull :
      ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).map reader)
        nullSet = 0 := le_antisymm ((dominated nullSet).trans_eq hnull) bot_le
  have jointNull : schedule.definition73ScheduledRegularJointMeasure presentations epsilon
      (reader ⁻¹' nullSet) = 0 := by
    rw [Measure.map_apply readerMeasurable hmeas] at mappedNull
    exact mappedNull
  have bottomVolume :
      (letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d M))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    have same : Fintype.ofFinite M.BottomEnd =
        Subtype.fintype M.IsBottomEnd := Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype M.BottomEnd ↦
      (show Measure (Definition73BottomEndPhaseConfiguration d M) from
      @volume (Definition73BottomEndPhaseConfiguration d M)
        (@MeasureSpace.pi M.BottomEnd enumeration (fun _ ↦ PhasePoint d)
          (fun _ ↦ inferInstance)))) same
  have jointEq : schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)).bind kernel :=
    congrArg (fun measure : Measure (Definition73BottomEndPhaseConfiguration d M) ↦
      measure.bind kernel) bottomVolume
  have integratedNull :
      (∫⁻ bottom : Definition73BottomEndPhaseConfiguration d M,
        kernel bottom (reader ⁻¹' nullSet)) = 0 := by
    rw [jointEq, Measure.bind_apply eventMeasurable kernel.aemeasurable] at jointNull
    exact jointNull
  exact (lintegral_eq_zero_iff (kernel.measurable_coe eventMeasurable)).mp integratedNull

/-- After one ordinary ALL-bottom exceptional set, every actual reduction
matching that bottom avoids the fixed null set in EVERY normalized reading
of its clocked original top phases. No physical endpoint is asserted. -/
theorem ae_definition73BottomEndPhase_actualReduction_clockedTop_notMem_of_volume_null
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (time : ℝ)
    (nullSet : Set (Configuration d data.incidence.lineCount))
    (hmeas : MeasurableSet nullSet)
    (hnull : (volume : Measure (Configuration d data.incidence.lineCount)) nullSet = 0) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
      ∀ (labels : NormalizedLineLabeling data.incidence)
        (N : ℕ) (gamma : RawTrajectory d N) (tau : ℝ≥0)
        (r : AssociatedTopologicalReduction data epsilon gamma tau),
        definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = bottom →
          (fun particle ↦ Kinetic.freeTransport time
            (r.absoluteClockEdgePhase
              (r.moleculeWellFormed.lineEndWellFormed.topEndOf
                (labels.symm particle)).1)) ∉ nullSet := by
  filter_upwards
    [schedule.ae_definition73RawBottomBoundaryKernel_clockedTop_preimage_null
      hpath presentations hd he time nullSet hmeas hnull,
     schedule.ae_definition73RawBottomBoundaryKernel_eq_dirac_of_actualReduction
      hpath presentations hd he] with bottom fibersNull actualDirac
  intro labels N gamma tau r boundary member
  have fiberNull := fibersNull labels
  have exactFiber := actualDirac N gamma tau r boundary
  have inEvent : (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
      (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence ↦
        fun particle ↦ Kinetic.freeTransport time
          (state.1 (hpath.lineEnds.topEndOf (labels.symm particle)).1)) ⁻¹' nullSet := member
  rw [exactFiber, Measure.dirac_apply_of_mem inEvent] at fiberNull
  exact one_ne_zero fiberNull

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
