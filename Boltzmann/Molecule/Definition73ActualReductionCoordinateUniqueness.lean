module

public import Boltzmann.Molecule.Definition73AlmostEverywhereActualReductionRegularity
public import Boltzmann.Molecule.Definition73RegularJointScheduleIndependence

/-!
# Uniform actual-reduction coordinate uniqueness and genuine Dirac fibers

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Definition 7.3
and Proposition 7.5, printed pages 27--28 and 64--67. At almost every
original bottom, every actual reduction has regular original absolute-clock
coordinates. The actual fixed-point and uniqueness theorems then identify
its complete original state and both genuine regular boundary measures.

All reductions, particle counts, trajectories and horizons are quantified
AFTER the same ordinary ALL-bottom exceptional set. The diameter and
molecule are fixed. Two such reductions with the same bottom have exactly
the same all-edge phases AND entire original atom-time function, even
when their physical particle labels or local horizons differ.

The Dirac coefficient is the proved genuine raw or independent residual
fiber law. It is not inferred from support, an aggregate integral identity
or an assumed Markov normalization. No reduction existence is asserted.
Equality of original coordinates does not identify independently labelled
physical trajectories, choose an actual reduction, impose a time domain,
prove a prescribed-flow identity or conclude Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}

/-- At almost every bottom, ANY TWO actual reductions matching it have
identical complete original absolute-clock phases and atom times. -/
theorem ae_definition73BottomEndPhase_actualReduction_coordinates_unique
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
      ∀ (N₁ N₂ : ℕ) (gamma₁ : RawTrajectory d N₁) (gamma₂ : RawTrajectory d N₂)
        (tau₁ tau₂ : ℝ≥0)
        (first : AssociatedTopologicalReduction data epsilon gamma₁ tau₁)
        (second : AssociatedTopologicalReduction data epsilon gamma₂ tau₂),
        definition73BottomEndPhaseRestriction first.absoluteClockEdgePhase = bottom →
        definition73BottomEndPhaseRestriction second.absoluteClockEdgePhase = bottom →
        (first.absoluteClockEdgePhase, first.absoluteClockAtomTimes) =
          (second.absoluteClockEdgePhase, second.absoluteClockAtomTimes) := by
  filter_upwards [schedule.ae_definition73BottomEndPhase_actualReduction_regularContact
    hpath presentations hd he] with bottom regular
  intro N₁ N₂ gamma₁ gamma₂ tau₁ tau₂ first second firstBoundary secondBoundary
  exact schedule.eq_of_regularContact_of_bottomEndPhase_eq hpath presentations epsilon
    (firstBoundary.trans secondBoundary.symm)
    (regular N₁ gamma₁ tau₁ first firstBoundary)
    (regular N₂ gamma₂ tau₂ second secondBoundary)

/-- Every actual reduction at a good bottom identifies the actual raw
boundary fiber with Dirac at its own complete original state. -/
theorem ae_definition73RawBottomBoundaryKernel_eq_dirac_of_actualReduction
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
      ∀ (N : ℕ) (gamma : RawTrajectory d N) (tau : ℝ≥0)
        (r : AssociatedTopologicalReduction data epsilon gamma tau),
        definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = bottom →
        schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom =
          Measure.dirac (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) := by
  filter_upwards [schedule.ae_definition73BottomEndPhase_actualReduction_regularContact
    hpath presentations hd he] with bottom regular
  intro N gamma tau r boundary
  exact schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
    hpath presentations epsilon bottom (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
    boundary (regular N gamma tau r boundary)

/-- The independently normalized strict residual fiber is Dirac at the
actual complete output history of EVERY reduction over almost every bottom. -/
theorem ae_definition73FixedBottomResidualDiracMeasure_eq_dirac_of_actualReduction
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
      ∀ (N : ℕ) (gamma : RawTrajectory d N) (tau : ℝ≥0)
        (r : AssociatedTopologicalReduction data epsilon gamma tau),
        definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = bottom →
        definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom =
          Measure.dirac (fun atom ↦ (presentations atom).kernelOutputCoordinates
            (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)) := by
  filter_upwards [schedule.ae_definition73BottomEndPhase_actualReduction_overlap_nongrazing
    hpath presentations hd he] with bottom nongrazing
  intro N gamma tau r boundary
  have actual := r.absoluteClock_residualDirac_eq_dirac_of_overlap_nongrazing
    schedule presentations (nongrazing N gamma tau r boundary)
  rw [boundary] at actual
  exact actual

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
