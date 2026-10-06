module

public import Boltzmann.Molecule.Definition73AssembledGeneralReductionRoundTrip
public import Boltzmann.Molecule.AssociatedReductionRegularityNongrazing
public import Boltzmann.Molecule.Definition73ResidualDiracTimeEventMass
public import Boltzmann.Molecule.Definition75AllScheduleTimePartition

/-!
# Actual nongrazing, no-tie C/O reduction existence at the original bottom

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Definition 7.3 and Proposition 7.5, printed pages 27--28, 32--33 and 64--67.
The event is literal existence of an actual trajectory and its complete
associated reduction, with the original normalized particle count and
absolute bottom tuple. Its actual absolute times must lie in the given
time set and outside the ORIGINAL time-tie set. Only the represented
original O-events are required to have nonzero PHYSICAL contact-normal
velocity, evaluated at their actual local events and bottom-port particles.
No virtual regularity or kernel mass occurs in the event definition.

For a time set contained in the original whole real domain D, this event
equals the existing regular-extension event with the same no-tie time
restriction. Forward regularity follows from the actual O nongrazing iff;
the reverse constructs the general C/O reduction, recovers its complete
original coordinates, and derives its physical O nongrazing from regularity.
All shared edges and fixed, free and empty ends are retained.

Measurability and the independent residual-Dirac indicator mass follow
from this exact pointwise equality. No arbitrary reduction's times are
declared injective, and no grazing or tie stratum is discarded. This is
NONGRAZING, NO-TIE existence, not the molecule-prescribed physical indicator,
an unrestricted physical measure, a nullity claim or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Boltzmann.HardSphere RawIncidence
open scoped NNReal ENNReal

noncomputable section

/-- Literal actual reduction existence with explicit no-tie times and
physical nongrazing only at the selected original O-events. -/
def definition73NongrazingNoTieAssociatedReductionTimeBottomSet
    {d : ℕ} (data : MoleculeData)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (timeSet : Set (Definition73RealAtomTimes data.incidence)) :
    Set (Definition73BottomEndPhaseConfiguration d data.incidence) :=
  {bottom | ∃ (gamma : RawTrajectory d data.incidence.lineCount)
      (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
    definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = bottom ∧
      r.absoluteClockAtomTimes ∈
        timeSet ∩ (definition75RealAtomTimeTieSet data.incidence)ᶜ ∧
      ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
        contactNormalVelocityScalar (gamma (r.events.eventTime atom))
          (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge (presentations atom).bottomFirst))).1.particle
          (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
            (data.incidence.portEdge (presentations atom).bottomSecond))).1.particle ≠ 0}

namespace MoleculeData.WellFormed

variable {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain data.layers tau)

include hWF hd hlowest labels presentations hepsilon hsub

/-- The actual general C/O nongrazing, no-tie existence event equals the
complete regular-extension event on exactly the same original time set. -/
theorem definition73NongrazingNoTieAssociatedReductionTimeBottomSet_eq_regularTimeExtension :
    definition73NongrazingNoTieAssociatedReductionTimeBottomSet
        (d := d) data presentations epsilon tau timeSet =
      definition73RegularTimeExtensionBottomSet presentations epsilon
        (timeSet ∩ (definition75RealAtomTimeTieSet data.incidence)ᶜ) := by
  ext bottom
  constructor
  · rintro ⟨gamma, r, boundary, time, nongrazing⟩
    exact ⟨(r.absoluteClockEdgePhase, r.absoluteClockAtomTimes), boundary,
      (r.absoluteClock_regularContact_iff_overlap_nongrazing presentations).mpr nongrazing,
      time⟩
  · rintro ⟨state, boundary, regular, time, noTie⟩
    have injective : Function.Injective state.2 := by
      by_contra notInjective
      exact noTie (mem_definition75RealAtomTimeTieSet_iff.mpr notInjective)
    let r := hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels presentations
      tau hepsilon state regular (hsub time) injective
    have phases : r.absoluteClockEdgePhase = state.1 :=
      hWF.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase
        hd hlowest labels presentations tau hepsilon state regular (hsub time) injective
    have times : r.absoluteClockAtomTimes = state.2 :=
      hWF.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
        hd hlowest labels presentations tau hepsilon state regular (hsub time) injective
    refine ⟨_, r, ?_, ?_, ?_⟩
    · rw [phases]
      exact boundary
    · rw [times]
      exact ⟨time, noTie⟩
    · apply (r.absoluteClock_regularContact_iff_overlap_nongrazing presentations).mp
      rw [phases, times]
      exact regular

/-- Measurability of actual nongrazing, no-tie reduction existence follows
from its proved regular-coordinate equality, not existential projection. -/
theorem measurableSet_definition73NongrazingNoTieAssociatedReductionTimeBottomSet
    (schedule : data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet) :
    MeasurableSet (definition73NongrazingNoTieAssociatedReductionTimeBottomSet
      (d := d) data presentations epsilon tau timeSet) := by
  rw [hWF.definition73NongrazingNoTieAssociatedReductionTimeBottomSet_eq_regularTimeExtension
    hd hlowest labels presentations tau hepsilon timeSet hsub]
  exact schedule.measurableSet_definition73RegularTimeExtensionBottomSet
    hWF.linePathWellFormed presentations epsilon _
      (hmeas.inter (measurableSet_definition75RealAtomTimeTieSet data.incidence).compl)

/-- The independent residual-Dirac time mass is the indicator of literal
nongrazing, no-tie actual reduction existence, at every original bottom. -/
theorem definition73ResidualDirac_noTieTime_mass_eq_nongrazingReduction_indicator
    (schedule : data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    definition73FixedBottomResidualDiracMeasure hWF.linePathWellFormed
      presentations epsilon bottom
        ((fun outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d ↦
          fun atom ↦ (outputs atom).2) ⁻¹'
          (timeSet ∩ (definition75RealAtomTimeTieSet data.incidence)ᶜ)) =
      if bottom ∈ definition73NongrazingNoTieAssociatedReductionTimeBottomSet
        data presentations epsilon tau timeSet then 1 else 0 := by
  rw [schedule.definition73FixedBottomResidualDiracMeasure_apply_time_eq_indicator
    hWF.linePathWellFormed presentations epsilon _
      (hmeas.inter (measurableSet_definition75RealAtomTimeTieSet data.incidence).compl)]
  rw [hWF.definition73NongrazingNoTieAssociatedReductionTimeBottomSet_eq_regularTimeExtension
    hd hlowest labels presentations tau hepsilon timeSet hsub]

end MoleculeData.WellFormed

end

end Boltzmann.Molecule
