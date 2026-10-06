module

public import Boltzmann.Molecule.Section10.Section12Consumers
public import Boltzmann.Molecule.Section10.PhysicalNoTwoHistory

/-!
# Physical regularity discharges the Section 12 no-two input

These consumers invoke the existing Proposition 12.2 elementary-piece and
exclusion proofs on actual reachable UP states. The formerly separate
NoTwoOvSegments argument is now proved either from a genuine regular
associated reduction or from an original regular Definition 7.3 history via
its established trajectory construction. Fullness and the actual reachable
nonempty cut remain explicit. No change to the cutting algorithm or to the
original particle, atom, edge, or history carriers is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable (molecule : LabeledMolecule)

/-- A genuine regular physical realization supplies the no-two fact needed
by the existing elementary-piece and exclusion consumer. -/
theorem section12_upStep_elementary_and_exclusions_of_regularReduction
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction molecule.data epsilon gamma tau)
    (presentations : molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom : molecule.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (full : molecule.data.incidence.IsFull)
    {state next : RawIncidence.UpState molecule.data.incidence}
    {cut : Finset molecule.data.incidence.Atom}
    (reach : molecule.data.incidence.UpReaches
      molecule.data.incidence.initialUpState state)
    (step : molecule.data.incidence.UpStep state cut next) (nonempty : cut.Nonempty) :
    molecule.data.incidence.MonoProperty state ∧
      molecule.data.incidence.PieceIsElementary state.remaining cut ∧
      ¬ molecule.data.incidence.PieceIsFortyFour state.remaining cut ∧
      ¬ molecule.data.incidence.PieceIsThirtyThreeB state.remaining cut :=
  molecule.section12_upStep_elementary_and_exclusions full
    (reduction.noTwoOvSegments_of_regularContact presentations regular) reach step nonempty

/-- An original regular whole-domain history supplies the actual physical
realization and therefore the Section 12 elementary-piece conclusion. The
injectivity premise is exactly the existing trajectory constructor's input. -/
theorem section12_upStep_elementary_and_exclusions_of_regularHistory
    {d : ℕ} (hd : 2 ≤ d) (hlowest : 1 ≤ molecule.data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling molecule.data.incidence)
    (presentations : molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (history : Definition73AllEdgeRealAssociatedVariables d molecule.data.incidence)
    (regular : ∀ atom : molecule.data.incidence.Atom,
      history ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : history.2 ∈ definition73RealAssociatedTimeDomain molecule.data.layers tau)
    (injective : Function.Injective history.2)
    (full : molecule.data.incidence.IsFull)
    {state next : RawIncidence.UpState molecule.data.incidence}
    {cut : Finset molecule.data.incidence.Atom}
    (reach : molecule.data.incidence.UpReaches
      molecule.data.incidence.initialUpState state)
    (step : molecule.data.incidence.UpStep state cut next) (nonempty : cut.Nonempty) :
    molecule.data.incidence.MonoProperty state ∧
      molecule.data.incidence.PieceIsElementary state.remaining cut ∧
      ¬ molecule.data.incidence.PieceIsFortyFour state.remaining cut ∧
      ¬ molecule.data.incidence.PieceIsThirtyThreeB state.remaining cut :=
  molecule.section12_upStep_elementary_and_exclusions full
    (molecule.wellFormed.noTwoOvSegments_of_definition73_regularHistory
      hd hlowest labels presentations tau hepsilon history regular domain injective)
    reach step nonempty

end

end Boltzmann.Molecule.LabeledMolecule
