module

public import Boltzmann.Molecule.Definition73AlmostEverywhereRegularContactState
public import Boltzmann.Molecule.Definition73ActualReductionRegularOrGrazing
public import Boltzmann.Molecule.AssociatedReductionRegularityNongrazing

/-!
# Almost every original bottom makes every actual reduction regular

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Definition 7.3, Remark 7.4(1), and Proposition 7.5, printed pages
27--28, 32--33 and 64--67. The genuine finite-prefix argument excludes
incoming grazing on one ordinary bottom-volume null set. Every actual
reduction supplies, at each original atom, either the exact regular
contact equations or a literal grazing O-event at its actual absolute time.
Consequently every actual reduction over a good bottom is regular.

The almost-everywhere quantifier PRECEDES all particle counts, trajectories,
horizons and associated reductions. There is no exceptional set depending
on a chosen trajectory and no measurability of a reduction selection or
existential projection is assumed. Actual absolute-clock phases and times
are used, and the boundary condition is the literal bottom restriction.

The existing proved physical-scalar equivalence then removes the O-event
nongrazing premise at these bottoms. This is an ordinary ALL-bottom
statement, including empty ends. It neither asserts that a reduction
exists nor identifies an existing reduction with the molecule-prescribed
flow, fixes empty-end parameters, identifies the full paper Delta, proves
the printed input-weight bridge, or concludes Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}

/-- One ordinary-bottom exceptional set suffices for ALL genuine reductions,
with all particle counts, trajectories and horizons quantified after AE. -/
theorem ae_definition73BottomEndPhase_actualReduction_regularContact
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
      ∀ (N : ℕ) (gamma : RawTrajectory d N) (tau : ℝ≥0)
        (r : AssociatedTopologicalReduction data epsilon gamma tau),
        definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = bottom →
        ∀ atom : data.incidence.Atom,
          (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) ∈
            (presentations atom).definition73RegularContactStateSet epsilon := by
  filter_upwards [schedule.ae_all_regularContactState_of_regular_or_grazing
    hpath presentations hd he] with bottom good
  intro N gamma tau r boundary
  exact good (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) boundary
    (fun atom ↦ r.absoluteClock_regularContact_or_grazing (presentations atom))

/-- Physical contact-normal velocity is nonzero at every selected original
O-event of EVERY actual reduction over almost every original bottom. -/
theorem ae_definition73BottomEndPhase_actualReduction_overlap_nongrazing
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
      ∀ (N : ℕ) (gamma : RawTrajectory d N) (tau : ℝ≥0)
        (r : AssociatedTopologicalReduction data epsilon gamma tau),
        definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = bottom →
        ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
          contactNormalVelocityScalar (gamma (r.events.eventTime atom))
            (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
              (data.incidence.portEdge (presentations atom).bottomFirst))).1.particle
            (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
              (data.incidence.portEdge (presentations atom).bottomSecond))).1.particle ≠ 0 := by
  filter_upwards [schedule.ae_definition73BottomEndPhase_actualReduction_regularContact
    hpath presentations hd he] with bottom good
  intro N gamma tau r boundary
  exact (r.absoluteClock_regularContact_iff_overlap_nongrazing presentations).mp
    (good N gamma tau r boundary)

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
