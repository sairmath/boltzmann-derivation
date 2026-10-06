module

public import Boltzmann.Molecule.Section10.PhysicalNoTwoRegular
public import Boltzmann.Molecule.Definition73AlmostEverywhereActualReductionRegularity
public import Boltzmann.Molecule.Definition73ActualReductionBottomEvent

/-!
# Uniform almost-everywhere physical nonrepetition

Proposition 10.4(2), printed pages 96--97 of the locked paper, follows for
every actual associated reduction above the same ordinary-bottom null set.
The existing finite-prefix regularity theorem supplies regular contact on
that set, before quantifying over particle counts, trajectories and horizons.
No realization, time-injectivity or nongrazing selection is assumed.

Consequently, a molecule violating the literal maximal-ov-segment condition
has an outer-null actual-reduction bottom event, for every original time
restriction. Positive mass of that event implies the structural condition.
This does not assert realization or positive mass for arbitrary exact F
membership. The event and the ordinary original bottom volume are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}

/-- A single ordinary-bottom null set works for all actual reductions,
particle counts, trajectories and horizons in Proposition 10.4(2). -/
theorem ae_definition73BottomEndPhase_actualReduction_noTwoOvSegments
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
      ∀ (N : ℕ) (gamma : RawTrajectory d N) (tau : ℝ≥0)
        (r : AssociatedTopologicalReduction data epsilon gamma tau),
        definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = bottom →
        data.incidence.NoTwoOvSegments := by
  filter_upwards [schedule.ae_definition73BottomEndPhase_actualReduction_regularContact
    hpath presentations hd he] with bottom good
  intro N gamma tau r boundary
  exact r.noTwoOvSegments_of_regularContact presentations (good N gamma tau r boundary)

/-- A molecule with a repeated pair of maximal segments has zero ordinary
bottom volume of actual associated reductions, for every time restriction.
No measurability of this existential event is needed for outer nullity. -/
theorem volume_definition73AssociatedReductionTimeBottomSet_eq_zero_of_not_noTwoOvSegments
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (failure : ¬ data.incidence.NoTwoOvSegments) :
    volume (definition73AssociatedReductionTimeBottomSet
      (d := d) data epsilon tau timeSet) = 0 := by
  have absent : ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
      bottom ∉ definition73AssociatedReductionTimeBottomSet data epsilon tau timeSet := by
    filter_upwards [schedule.ae_definition73BottomEndPhase_actualReduction_noTwoOvSegments
      hpath presentations hd he] with bottom good
    rintro ⟨gamma, r, boundary, _⟩
    exact failure (good _ gamma tau.1 r boundary)
  exact measure_eq_zero_iff_ae_notMem.mpr absent

/-- A nonzero actual-reduction bottom event discharges the physical
nonrepetition input of the Section 10 cutting interfaces. -/
theorem noTwoOvSegments_of_volume_definition73AssociatedReductionTimeBottomSet_ne_zero
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (nonzero : volume (definition73AssociatedReductionTimeBottomSet
      (d := d) data epsilon tau timeSet) ≠ 0) :
    data.incidence.NoTwoOvSegments := by
  by_contra failure
  exact nonzero
    (schedule.volume_definition73AssociatedReductionTimeBottomSet_eq_zero_of_not_noTwoOvSegments
      hpath presentations hd he tau timeSet failure)

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
