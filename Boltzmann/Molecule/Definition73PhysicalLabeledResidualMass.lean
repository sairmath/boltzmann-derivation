module

public import Boltzmann.Molecule.Definition73PhysicalLabeledReductionExistence

/-!
# Exact residual time mass at physical initial configurations

Locked source: arXiv:2408.07818v3, Definition 3.22 and Proposition 7.5,
especially equation (7.10), printed pages 32--33 and 65--67. The genuinely
normalized independent residual-Dirac time mass, evaluated at the exact
clocked original bottom of a physical initial configuration, is almost
everywhere the indicator of ACTUAL associated-reduction existence in the
specified original labeling and time set.

The physical-to-bottom map is the existing inverse normalized chart
followed by the existing negative-origin bottom clock. Its proved
preservation of the SAME ordinary volume transfers the previously proved
bottom fiber law. The actual labeled-existence comparison changes only
the almost-everywhere event indicator. There is no inference of a fiber
law from an aggregate measure identity or from support alone.

The original measurable time set remains an arbitrary subset of the
WHOLE real domain. No tie or grazing restriction is appended. All
normalized particles, original bottom coordinates and empty ends remain.
Actual existence is not the molecule-prescribed indicator of (3.8):
governing dynamics, fixed-end parameters and the separate printed input
sign are not identified, and Proposition 7.5 is not claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Classical MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

/-- The genuine independent residual time fiber at almost every physical
initial configuration is the actual labeled-reduction existence indicator,
with the exact original clock, time set and ordinary volume. -/
theorem ae_definition73ResidualDirac_time_mass_eq_physicalLabeledReduction_indicator
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (timeSet : Set (Definition73RealAtomTimes data.incidence))
    (hsub : timeSet ⊆ definition73RealAssociatedTimeDomain data.layers tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hmeas : MeasurableSet timeSet) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      definition73FixedBottomResidualDiracMeasure hWF.linePathWellFormed
        presentations epsilon
          (definition73BottomClockOriginMeasurableEquiv
            (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
            ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
              hWF.lineEndWellFormed labels d).symm initial))
          ((fun outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d ↦
            fun atom ↦ (outputs atom).2) ⁻¹' timeSet) =
        if initial ∈ definition73PhysicalLabeledReductionTimeSet
          data epsilon tau labels timeSet then 1 else 0 := by
  have transferred :=
    (measurePreserving_definition73PhysicalInitialBottom hWF.lineEndWellFormed labels
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).quasiMeasurePreserving.ae
        (hWF.ae_definition73ResidualDirac_time_mass_eq_reduction_indicator
          hd hlowest labels presentations tau hepsilon timeSet hsub schedule hmeas)
  filter_upwards [transferred,
    hWF.definition73PhysicalLabeledReductionTimeSet_ae_eq_bottom_preimage
      hd hlowest labels presentations tau hepsilon timeSet hsub schedule]
      with initial mass eventEq
  exact mass.trans
    (congrArg (fun assertion : Prop ↦ if assertion then (1 : ℝ≥0∞) else 0) eventEq.symm)

end

end Boltzmann.Molecule.MoleculeData.WellFormed
