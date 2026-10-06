module

public import Boltzmann.HardSphere.Section15PrescribedWordRigidity
public import Boltzmann.Molecule.Section15CausalWordRigidityAE

/-!
# One existing common initial null set supplies prescribed-word rigidity

Reuse the established boundary genericity for ALL governing properties:
initial radius contact is null, and all finite actual events exclude every
pre-collisional pair in the full outgoing configuration. Specialize only
after the initial AE quantifier. This discharges the exact hypotheses of
the new prescribed pointwise rigidity for all labels, actual certificates,
regular queries and candidate words. No time-indexed exceptional union,
cap-rule identification or additional contact-genericity input is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open HardSphere MeasureTheory
open scoped NNReal
noncomputable section

/-- ONE original initial conull set precedes all prescribed label choices,
certificates, finite query horizons and candidate words. Every admitted
candidate has the exact actual event count and the full physical output. -/
theorem section15_ae_prescribed_allFiniteQueries_word_length_and_output
    {data : MoleculeData} {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (labels : NormalizedLineLabeling data.incidence)
        (certificate : ModifiedDynamicsCertificate epsilon
          (section15PrescribedHistoryGoverning labels) initial)
        (query : ℝ≥0) (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
        (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}),
        definition73HistoryWordGate positive (section15PrescribedLineWordEnabled labels)
          word [] 0 (query : ℝ) (fun line => initial (labels line)) →
        word.length = regular.strictPastCollisionCount ∧
          definition73ActualCollisionWordBranch positive word (fun line => initial (labels line)) =
            definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
              (certificate.trajectory query) := by
  filter_upwards [HardSphere.ae_initialConfiguration_noContact
    (d := d) (N := data.incidence.lineCount) positive,
    section15_ae_bareModified_allFiniteEvents_outgoing_not_precollisional
      (M := data.incidence) dimension positive] with initial noContact noOutgoing
  intro labels certificate query regular word admitted
  apply certificate.section15_prescribed_word_length_output_of_boundaryExclusion
    labels regular ?_ ?_ word admitted
  · intro first second _different
    exact noContact first second
  · intro time timeIn first second normal collision
    exact noOutgoing _ certificate time (regular.mono timeIn) first second normal collision

end
end Boltzmann.Molecule
