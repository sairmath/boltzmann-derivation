module

public import Boltzmann.Molecule.Section10.PhysicalNoTwoMeasure
public import Boltzmann.Molecule.Section10.Section12Consumers

/-!
# Section 12 piece shapes without an independent physical hypothesis

For the actual regular integral on any measurable subset of the whole
original time domain, either the contribution measure is zero or every
given reachable UP step has the elementary shape and exclusions of the
existing Proposition 12.2(1) consumer. Both alternatives are proved from
the unchanged structures. The no-double-ov-segment hypothesis is no longer
an input, and positive mass is not assumed. The literal UP execution,
fullness and the original physical assembly parameters remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory

noncomputable section

variable (molecule : LabeledMolecule) {d : ℕ}

/-- The original all-edge contribution either vanishes or satisfies the
actual Section 12 piece-shape consumer, without a no-two premise. -/
theorem section12_zero_measure_or_upStep_elementary_and_exclusions
    (full : molecule.data.incidence.IsFull) (hd : 2 ≤ d)
    (hlowest : 1 ≤ molecule.data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling molecule.data.incidence)
    (presentations : molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (timeSet : Set (Definition73RealAtomTimes molecule.data.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain molecule.data.layers tau)
    (schedule : molecule.data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet)
    {state next : RawIncidence.UpState molecule.data.incidence}
    {cut : Finset molecule.data.incidence.Atom}
    (reach : molecule.data.incidence.UpReaches
      molecule.data.incidence.initialUpState state)
    (step : molecule.data.incidence.UpStep state cut next) (nonempty : cut.Nonempty) :
    (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).restrict
        (Prod.snd ⁻¹' timeSet) = 0 ∨
      molecule.data.incidence.MonoProperty state ∧
        molecule.data.incidence.PieceIsElementary state.remaining cut ∧
        ¬ molecule.data.incidence.PieceIsFortyFour state.remaining cut ∧
        ¬ molecule.data.incidence.PieceIsThirtyThreeB state.remaining cut := by
  by_cases noTwo : molecule.data.incidence.NoTwoOvSegments
  · exact Or.inr
      (molecule.section12_upStep_elementary_and_exclusions full noTwo reach step nonempty)
  · exact Or.inl
      (molecule.wellFormed.definition73ScheduledRegularJointMeasure_restrict_eq_zero_of_not_noTwoOvSegments
        hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas noTwo)

/-- The same proved zero-or-structural alternative on the unchanged
original full-star/real-time associated carrier. -/
theorem section12_zero_full_measure_or_upStep_elementary_and_exclusions
    (full : molecule.data.incidence.IsFull) (hd : 2 ≤ d)
    (hlowest : 1 ≤ molecule.data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling molecule.data.incidence)
    (presentations : molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (timeSet : Set (Definition73RealAtomTimes molecule.data.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain molecule.data.layers tau)
    (schedule : molecule.data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet)
    {state next : RawIncidence.UpState molecule.data.incidence}
    {cut : Finset molecule.data.incidence.Atom}
    (reach : molecule.data.incidence.UpReaches
      molecule.data.incidence.initialUpState state)
    (step : molecule.data.incidence.UpStep state cut next) (nonempty : cut.Nonempty) :
    (schedule.definition73FullRegularAssociatedMeasure (d := d)
      full molecule.wellFormed.linePathWellFormed presentations epsilon).restrict
        (Prod.snd ⁻¹' timeSet) = 0 ∨
      molecule.data.incidence.MonoProperty state ∧
        molecule.data.incidence.PieceIsElementary state.remaining cut ∧
        ¬ molecule.data.incidence.PieceIsFortyFour state.remaining cut ∧
        ¬ molecule.data.incidence.PieceIsThirtyThreeB state.remaining cut := by
  by_cases noTwo : molecule.data.incidence.NoTwoOvSegments
  · exact Or.inr
      (molecule.section12_upStep_elementary_and_exclusions full noTwo reach step nonempty)
  · exact Or.inl
      (molecule.wellFormed.definition73FullRegularAssociatedMeasure_restrict_eq_zero_of_not_noTwoOvSegments
        hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas full noTwo)

end

end Boltzmann.Molecule.LabeledMolecule
