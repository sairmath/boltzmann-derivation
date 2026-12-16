module

public import Boltzmann.Molecule.Definition73AssembledReductionRoundTrip
public import Boltzmann.Molecule.AssociatedReductionCollisionTimeInjectivity
public import Boltzmann.Molecule.AssociatedReductionResidualContact
public import Boltzmann.Molecule.Definition73ResidualDiracTimeEventMass
public import Boltzmann.Molecule.Definition75AllScheduleTimePartition

/-!
# Exact actual-reduction bottom event on the no-tie domain

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Definition 7.3 and Proposition 7.5 proof part 1, printed pages 27--28,
32--33 and 64--67. The event here asserts existence of a genuine associated
topological reduction of an actual trajectory with the original normalized
particle count, with its reconstructed absolute bottom phases equal to the
given original bottom tuple and its absolute atom times in the stated set.
It is not defined through an integration kernel or a prescribed flow.

For a C-molecule and a time set contained in the original whole domain D,
this event is EXACTLY the complete regular-extension event with the same
time restriction and the explicit exclusion of the original time-tie set.
The forward implication uses an actual reduction's regular coordinates and
its actual collision bijection. The reverse constructs the entire actual
reduction and uses the proved original phase/time round trip. No phase or
particle alignment and no reduction certificate is supplied as a premise.

Measurability follows from this proved equality and the existing regular
extension theorem, not from an arbitrary existential projection. The actual
independent residual-Dirac mass of the NO-TIE time restriction equals this
actual existence indicator. The no-tie restriction is not removed: no
ambient null-set argument is transferred to a singular contact measure.
Existence of a trajectory with a reduction is not identification with the
molecule-prescribed trajectory. This is neither that physical indicator
nor the printed input-weight bridge, general O case, or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Boltzmann.HardSphere RawIncidence
open scoped NNReal ENNReal

noncomputable section

/-- Literal existence of an actual normalized-count trajectory and full
associated reduction with the stated original absolute bottom and times. -/
def definition73AssociatedReductionTimeBottomSet
    {d : ℕ} (data : MoleculeData) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (timeSet : Set (Definition73RealAtomTimes data.incidence)) :
    Set (Definition73BottomEndPhaseConfiguration d data.incidence) :=
  {bottom | ∃ (gamma : RawTrajectory d data.incidence.lineCount)
      (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
    definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase = bottom ∧
      r.absoluteClockAtomTimes ∈ timeSet}

namespace MoleculeData.WellFormed

variable {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hC : data.incidence.IsCMolecule)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain data.layers tau)

include hWF hd hlowest labels presentations hepsilon hC hsub

/-- Actual C-only reduction existence equals complete regular extension
on the literal time restriction with its necessary no-tie condition. -/
theorem definition73AssociatedReductionTimeBottomSet_eq_regularTimeExtension :
    definition73AssociatedReductionTimeBottomSet (d := d) data epsilon tau timeSet =
      definition73RegularTimeExtensionBottomSet presentations epsilon
        (timeSet ∩ (definition75RealAtomTimeTieSet data.incidence)ᶜ) := by
  ext bottom
  constructor
  · rintro ⟨gamma, r, boundary, time⟩
    refine ⟨(r.absoluteClockEdgePhase, r.absoluteClockAtomTimes), boundary,
      r.absoluteClock_regularContact_of_isCMolecule presentations hC, time, ?_⟩
    intro tie
    exact (mem_definition75RealAtomTimeTieSet_iff.mp tie)
      (r.absoluteClockAtomTimes_injective_of_isCMolecule hC)
  · rintro ⟨state, boundary, regular, time, noTie⟩
    have injective : Function.Injective state.2 := by
      by_contra notInjective
      exact noTie (mem_definition75RealAtomTimeTieSet_iff.mpr notInjective)
    let r := hWF.definition73AssembledAssociatedReduction hd hlowest labels presentations
      tau hepsilon state hC regular (hsub time) injective
    refine ⟨_, r, ?_, ?_⟩
    · change definition73BottomEndPhaseRestriction
        (hWF.definition73AssembledAssociatedReduction hd hlowest labels presentations
          tau hepsilon state hC regular (hsub time) injective).absoluteClockEdgePhase = bottom
      rw [hWF.definition73AssembledAssociatedReduction_absoluteClockEdgePhase
        hd hlowest labels presentations tau hepsilon state hC regular (hsub time) injective]
      exact boundary
    · change (hWF.definition73AssembledAssociatedReduction hd hlowest labels presentations
        tau hepsilon state hC regular (hsub time) injective).absoluteClockAtomTimes ∈ timeSet
      rw [hWF.definition73AssembledAssociatedReduction_absoluteClockAtomTimes
        hd hlowest labels presentations tau hepsilon state hC regular (hsub time) injective]
      exact time

/-- The genuine reduction-existence event is measurable by its exact
regular-coordinate characterization, not by projecting an arbitrary set. -/
theorem measurableSet_definition73AssociatedReductionTimeBottomSet
    (schedule : data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet) :
    MeasurableSet (definition73AssociatedReductionTimeBottomSet
      (d := d) data epsilon tau timeSet) := by
  rw [hWF.definition73AssociatedReductionTimeBottomSet_eq_regularTimeExtension
    hd hlowest labels presentations tau hepsilon hC timeSet hsub]
  exact schedule.measurableSet_definition73RegularTimeExtensionBottomSet
    hWF.linePathWellFormed presentations epsilon _
      (hmeas.inter (measurableSet_definition75RealAtomTimeTieSet data.incidence).compl)

/-- The actual residual-Dirac mass on the explicit no-tie restriction is
exactly the indicator of genuine associated-reduction existence. -/
theorem definition73ResidualDirac_noTieTime_mass_eq_reduction_indicator
    (schedule : data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    definition73FixedBottomResidualDiracMeasure hWF.linePathWellFormed
      presentations epsilon bottom
        ((fun outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d ↦
          fun atom ↦ (outputs atom).2) ⁻¹'
          (timeSet ∩ (definition75RealAtomTimeTieSet data.incidence)ᶜ)) =
      if bottom ∈ definition73AssociatedReductionTimeBottomSet data epsilon tau timeSet
      then 1 else 0 := by
  rw [schedule.definition73FixedBottomResidualDiracMeasure_apply_time_eq_indicator
    hWF.linePathWellFormed presentations epsilon _
      (hmeas.inter (measurableSet_definition75RealAtomTimeTieSet data.incidence).compl)]
  rw [hWF.definition73AssociatedReductionTimeBottomSet_eq_regularTimeExtension
    hd hlowest labels presentations tau hepsilon hC timeSet hsub]

end MoleculeData.WellFormed

end

end Boltzmann.Molecule
