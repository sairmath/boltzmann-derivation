module

public import Boltzmann.Molecule.Section15PrescribedReplayReconciliation
public import Boltzmann.HardSphere.AlexanderFiniteSelectionAgreement

/-!
# Reuse the actual Chapter-5 flow for the constructed prescribed selector

The two existing computed governing properties are proved equal, and the
finite selector agrees with the actual Alexander realization on one original
initial conull set. Combine those proved facts: every raw fallback of the
constructed prescribed selector is the existing Chapter-5 physical replay
flow, before all nonnegative queries. Neither governing identity nor flow
agreement is a premise. The separate geometric Definition-3.17 oracle and
printed input-sign issue are not identified by this result.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

/-- The existing Chapter-5 raw physical replay and constructed prescribed
selection coincide on ONE initial conull set, before all times and fallbacks. -/
theorem ae_section15ConstructedPrescribedSelection_eq_section5Replay
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (fallback : ℝ≥0 → Configuration d data.incidence.lineCount →
          Configuration d data.incidence.lineCount) (query : ℝ≥0),
        (alexanderFiniteCanonicalSelection dimension positive
          (section15PrescribedHistoryGoverning labels)).flowMapWithFallback fallback query initial =
        (alexanderModifiedDynamicsRegularRealization dimension positive
          (section5CausalReplayGoverning labels)).flowMap query initial := by
  rw [section15PrescribedHistoryGoverning_eq_section5CausalReplayGoverning wf labels]
  filter_upwards [ae_alexanderFiniteCanonicalSelection_allGoverning_allTimes_allFallbacks
    (N := data.incidence.lineCount) dimension positive] with initial agreement
  exact agreement (section5CausalReplayGoverning labels)

end
end Boltzmann.HardSphere
