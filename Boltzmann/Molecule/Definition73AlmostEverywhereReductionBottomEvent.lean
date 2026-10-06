module

public import Boltzmann.Molecule.Definition73BottomWholeDomainTimeInjectivity
public import Boltzmann.Molecule.Definition73AlmostEverywhereActualReductionRegularity
public import Boltzmann.Molecule.Definition73ActualReductionBottomEvent
public import Boltzmann.Molecule.Definition73AssembledGeneralReductionRoundTrip

/-!
# Almost-everywhere actual reduction existence without tie or grazing restrictions

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24, Definition 7.3, and Proposition 7.5, printed pages
27--28, 32--33 and 64--67. The EXISTING actual reduction-existence
bottom event is compared with the EXISTING complete regular-extension
event, on an arbitrary original time set contained in the WHOLE real D.
Neither event is redefined, and no tie or nongrazing restriction is added.

At almost every ordinary ALL-bottom tuple, every actual reduction has
regular original coordinates. At those same good bottoms, every complete
regular state in the whole domain has injective original atom times.
The latter fact permits the genuine general C/O assembly and its complete
associated reduction; the exact full phase/time round trip recovers the
given bottom and time tuple. The normalized particle count, original
associated horizon, local-clock shift, all edges and all end statuses are
unchanged. The exceptional sets precede all chosen states and reductions.

The first comparison needs no measurability of the time set. For a
measurable time set, the original actual existence event is proved only
NULL measurable in ordinary bottom volume, by its AE equality to the
measurable regular-extension event. The independent residual-Dirac time
mass then equals its indicator almost everywhere, with the original time
set intact. No measurable existential projection, chosen reduction map,
nonzero mass, fullness, C-only premise or assumed time injectivity is used.

Actual associated-reduction EXISTENCE is not the molecule-prescribed
trajectory indicator in (3.8). No governing-flow identity, printed-minus
input-weight bridge, unrestricted physical Delta, or Proposition 7.5
conclusion is asserted by these results.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal ENNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain data.layers tau)

include hWF hd hlowest labels presentations hepsilon hsub

/-- The literal actual-reduction existence event and the complete regular
extension event agree AE in ordinary ALL-bottom volume, without deleting
ties or grazing events and without assuming the time set measurable. -/
theorem definition73AssociatedReductionTimeBottomSet_ae_eq_regularTimeExtension
    (schedule : data.incidence.Definition73AtomLinearization) :
    definition73AssociatedReductionTimeBottomSet (d := d) data epsilon tau timeSet =ᵐ[
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))]
        definition73RegularTimeExtensionBottomSet presentations epsilon timeSet := by
  have positiveDimension : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  filter_upwards
    [schedule.ae_definition73BottomEndPhase_actualReduction_regularContact
      hWF.linePathWellFormed presentations positiveDimension hepsilon,
     schedule.ae_definition73BottomEndPhase_regular_wholeDomain_time_injective
      hWF.linePathWellFormed presentations positiveDimension hepsilon data.layers tau]
      with bottom actualRegular regularInjective
  apply propext
  constructor
  · rintro ⟨gamma, reduction, boundary, time⟩
    exact ⟨(reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes),
      boundary, actualRegular data.incidence.lineCount gamma tau.1 reduction boundary, time⟩
  · rintro ⟨state, boundary, regular, time⟩
    have injective : Function.Injective state.2 :=
      regularInjective state boundary regular (hsub time)
    let reduction := hWF.definition73AssembledGeneralAssociatedReduction
      hd hlowest labels presentations tau hepsilon state regular (hsub time) injective
    have phases : reduction.absoluteClockEdgePhase = state.1 :=
      hWF.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase
        hd hlowest labels presentations tau hepsilon state regular (hsub time) injective
    have times : reduction.absoluteClockAtomTimes = state.2 :=
      hWF.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
        hd hlowest labels presentations tau hepsilon state regular (hsub time) injective
    refine ⟨_, reduction, ?_, ?_⟩
    · rw [phases]
      exact boundary
    · rw [times]
      exact time

/-- Measurable original time sets give a NULL measurable actual existence
event. Borel measurability of an unrestricted existential projection is
not claimed; the proved AE regular-extension comparison is used instead. -/
theorem nullMeasurableSet_definition73AssociatedReductionTimeBottomSet
    (schedule : data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet) :
    NullMeasurableSet
      (definition73AssociatedReductionTimeBottomSet (d := d) data epsilon tau timeSet)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
  have regularMeasurable := schedule.measurableSet_definition73RegularTimeExtensionBottomSet
    (d := d) hWF.linePathWellFormed presentations epsilon timeSet hmeas
  exact regularMeasurable.nullMeasurableSet.congr
    (hWF.definition73AssociatedReductionTimeBottomSet_ae_eq_regularTimeExtension
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule).symm

/-- On the UNCHANGED measurable time set, actual independent residual-Dirac
mass is AE the indicator of original actual associated-reduction existence.
No no-tie or nongrazing event occurs on either side. -/
theorem ae_definition73ResidualDirac_time_mass_eq_reduction_indicator
    (schedule : data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d data.incidence ∂volume,
      definition73FixedBottomResidualDiracMeasure hWF.linePathWellFormed
        presentations epsilon bottom
          ((fun outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d ↦
            fun atom ↦ (outputs atom).2) ⁻¹' timeSet) =
        if bottom ∈ definition73AssociatedReductionTimeBottomSet data epsilon tau timeSet
        then 1 else 0 := by
  filter_upwards
    [hWF.definition73AssociatedReductionTimeBottomSet_ae_eq_regularTimeExtension
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule] with bottom equal
  rw [schedule.definition73FixedBottomResidualDiracMeasure_apply_time_eq_indicator
    hWF.linePathWellFormed presentations epsilon timeSet hmeas bottom]
  exact congrArg (fun assertion : Prop ↦ if assertion then (1 : ℝ≥0∞) else 0) equal.symm

end

end Boltzmann.Molecule.MoleculeData.WellFormed
